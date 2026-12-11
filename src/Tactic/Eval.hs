-- | Reasoning about evaluation.
module Tactic.Eval
  ( evalBy
  , Leaf (..)
  , symex
  , adapt
  , adaptTerm
  , evaluations
  , absurdity
  , evaluate
  , evaluateAtSomeDepth
  ) where

import Control.Monad (foldM)
import Data.Foldable (find)
import Data.List (nub, partition)
import Data.Set qualified as Set
import Data.Text (Text)
import DeBruijn (pattern I1, pattern IZ)

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Tactic
import Tactic.Clause

-- | Conclude an evaluation by the named clause.
evalBy :: Text -> [Tm0] -> [Thm] -> Tactic Thm
evalBy = byClause Evaluates

-- | What symbolic execution could not take further.
data Leaf = Leaf
  { facts :: [Thm]
  , learned :: [Thm]
  -- ^ Equations @x = t@ used, in order, to replace @x@ by @t@.
  , goal :: Fm0
  -- ^ What is to be proved here: the goal after those replacements.
  }

-- | Run evaluations backwards for as long as their code says how they
-- came about, branching where it does not decide, and closing branches
-- that are contradictory.
--
-- Each given fact may be taken through @depth@ nested applications.
-- Variables that turn out to equal a tree are replaced by it, in the
-- facts and in the goal, except the @rigid@ ones.
symex :: Int -> [Name] -> Fm0 -> [Thm] -> (Leaf -> Tactic Thm) -> Tactic Thm
symex depth rigid goal0 initial use = go goal0 [] (map (depth,) initial)
  where
    go goal learned facts = do
      let (equations, rest) = partition (isEquation . snd) facts
      decomposeAll (map snd equations) >>= \case
        Refuted bot -> exFalso goal bot
        Equations es -> case pickJust (orient rigid) es of
          Just (orientation, others) -> do
            (x, t, eq) <- orientation
            es' <- traverse (rewrite eq) others
            rest' <- traverse (traverse (rewrite eq)) rest
            let motive = abstract x goal
            result <- go (instantiate t motive) (eq : learned) (map (0,) es' <> rest')
            if x `Set.member` freeVars goal
              then sym eq >>= \back -> rule (Subst motive back result)
              else pure result
          Nothing ->
            firstJust absurdity (map snd rest) >>= \case
              Just bot -> exFalso goal bot
              Nothing -> case pickJust invertible rest of
                Nothing -> use (Leaf (es <> map snd rest) (reverse learned) goal)
                Just ((n, evaluation), others) ->
                  casesOf evaluation goal $ \c -> do
                    let n' = if c.clause == "app" then n - 1 else n
                    go goal learned (map (0,) (c.equations <> es) <> map (n',) c.premises <> others)

-- | Bring a theorem from outside a leaf in line with its facts.
adapt :: Leaf -> Thm -> Tactic Thm
adapt leaf thm = foldM (flip rewrite) thm leaf.learned

-- | A term from outside a leaf, as the leaf's facts would have it.
adaptTerm :: Leaf -> Tm0 -> Tm0
adaptTerm leaf term = foldl replaceVar term leaf.learned
  where
    replaceVar t eq = case eq.concl of
      Equal (Var (Free x)) replacement ->
        t >>= \case
          Free y | y == x -> replacement
          other -> Var other
      _ -> t

-- | The evaluations a leaf was left with.
evaluations :: Leaf -> [Thm]
evaluations leaf = [fact | fact <- leaf.facts, Eval{} <- [fact.concl]]

isEquation :: Thm -> Bool
isEquation thm = case thm.concl of
  Equal _ _ -> True
  _ -> False

-- | A variable the equation lets us eliminate, the term to put in its
-- place, and the equation oriented from the one to the other.
orient :: [Name] -> Thm -> Maybe (Tactic (Name, Tm0, Thm))
orient rigid eq = case eq.concl of
  Equal s (Var (Free y)) | eliminable y s -> Just ((y,s,) <$> sym eq)
  Equal (Var (Free x)) t | eliminable x t -> Just (pure (x, t, eq))
  _ -> Nothing
  where
    eliminable x t = x `notElem` rigid && x `Set.notMember` termFreeVars t

invertible :: (Int, Thm) -> Maybe (Int, Thm)
invertible (n, thm) = case thm.concl of
  Eval _ _ code _ | decided code -> Just (n, thm)
  _ -> Nothing
  where
    decided = \case
      CVar Zero -> True
      CVar (Succ _) -> True
      CQuote _ -> True
      CPair _ _ -> True
      CLam _ _ -> True
      CLet _ _ -> True
      CSplit{} -> True
      CEq{} -> True
      CApp _ _ -> n > 0
      _ -> False

-- | Falsity, from a fact that denies a trivial equation or says that a
-- pair is not one.
absurdity :: Thm -> Tactic (Maybe Thm)
absurdity fact = case fact.concl of
  Bot -> pure (Just fact)
  Imp (Equal s t) Bot | s == t -> Just <$> (refl s >>= mp fact)
  All _ (All _ (Imp (Equal subject (Var (Bound I1) :. Var (Bound IZ))) Bot))
    | Just (l :. r) <- strengthen subject ->
        Just <$> (allE l fact >>= allE r >>= \denial -> refl (l :. r) >>= mp denial)
  _ -> pure Nothing

pickJust :: (a -> Maybe b) -> [a] -> Maybe (b, [a])
pickJust f = go []
  where
    go seen = \case
      [] -> Nothing
      x : xs -> case f x of
        Just y -> Just (y, reverse seen <> xs)
        Nothing -> go (x : seen) xs

firstJust :: (a -> Tactic (Maybe b)) -> [a] -> Tactic (Maybe b)
firstJust f = \case
  [] -> pure Nothing
  x : xs -> f x >>= maybe (firstJust f xs) (pure . Just)

-- | The depth an evaluation can be had at.
data Depth
  = -- | Any numeral from this one up.
    AtLeast Int
  | -- | This one only: it rests on a known evaluation at a depth that is
    -- not a numeral.
    Exactly Tm0

-- | How code evaluates, short of the depth.
data Plan = Plan
  { value :: Tm0
  , depth :: Depth
  , at :: Tm0 -> Tactic Thm
  }

-- | Evaluate code forwards to a theorem @Eval depth env code value@.
--
-- A known evaluation is used wherever it applies. Elsewhere the code and
-- environment must be explicit enough to decide each step; the denials
-- that a comparison or a split of an unknown value needs are also looked
-- up among the known facts.
evaluate :: [Thm] -> Tm0 -> Tm0 -> Tm0 -> Tactic Thm
evaluate known k env code = plan known env code >>= \p -> p.at k

-- | 'evaluate', at the least depth that will do.
evaluateAtSomeDepth :: [Thm] -> Tm0 -> Tm0 -> Tactic Thm
evaluateAtSomeDepth known env code = do
  p <- plan known env code
  p.at $ case p.depth of
    AtLeast n -> numeral n
    Exactly k -> k

plan :: [Thm] -> Tm0 -> Tm0 -> Tactic Plan
plan known = go
  where
    go r code = case [(thm, k, v) | thm <- known, Eval k r' code' v <- [thm.concl], r' == r, code' == code] of
      (thm, k, v) : _ -> pure (Plan v (Exactly k) (known' k thm r code))
      [] -> byClauses r code

    -- A known evaluation, or at another depth the clauses again.
    known' k thm r code k'
      | k == k' = pure thm
      | otherwise = byClauses r code >>= \p -> p.at k'

    byClauses r code = case code of
      CVar Zero | u :. rest <- r -> leaf u (\k -> evalBy "var-here" [k, u, rest] [])
      CVar (Succ n) | u :. rest <- r -> do
        inner <- go rest (CVar n)
        node [inner] inner.value $ \k ->
          evalBy "var-there" [k, u, rest, n, inner.value]
      CQuote v -> leaf v (\k -> evalBy "quote" [k, r, v] [])
      CPair a b -> do
        left <- go r a
        right <- go r b
        node [left, right] (left.value :. right.value) $ \k ->
          evalBy "pair" [k, r, a, b, left.value, right.value]
      CLam e b -> do
        captured <- go r e
        node [captured] (Clo captured.value b) $ \k ->
          evalBy "lam" [k, r, e, b, captured.value]
      CApp f a -> do
        function <- go r f
        argument <- go r a
        case function.value of
          Clo s b -> do
            body <- go (argument.value :. s) b
            inner <- together [function, argument, body]
            let parts k = traverse (\p -> p.at k) [function, argument, body]
                applied = \case
                  Succ k -> parts k >>= evalBy "app" [k, r, f, a, s, b, argument.value, body.value]
                  _ -> failWith "evaluate: an application needs a depth of at least one"
            pure (Plan body.value (deeper inner) applied)
          _ -> failWith "evaluate: applying something not known to be a closure"
      CLet a b -> do
        definition <- go r a
        body <- go (definition.value :. r) b
        node [definition, body] body.value $ \k ->
          evalBy "let" [k, r, a, b, definition.value, body.value]
      CSplit s a b -> do
        scrutinee <- go r s
        case scrutinee.value of
          x :. y -> do
            branch <- go (x :. y :. r) a
            node [scrutinee, branch] branch.value $ \k ->
              evalBy "split-pair" [k, r, s, a, b, x, y, branch.value]
          sv -> do
            atomic <- isNotPair sv
            branch <- go r b
            node [scrutinee, branch] branch.value $ \k parts ->
              evalBy "split-atom" [k, r, s, a, b, sv, branch.value] (insertAt 1 atomic parts)
      CEq a b t e -> do
        left <- go r a
        right <- go r b
        if left.value == right.value
          then do
            branch <- go r t
            node [left, right, branch] branch.value $ \k ->
              evalBy "eq-same" [k, r, a, b, t, e, left.value, branch.value]
          else do
            different <- distinct left.value right.value
            branch <- go r e
            node [left, right, branch] branch.value $ \k parts ->
              evalBy
                "eq-different"
                [k, r, a, b, t, e, left.value, right.value, branch.value]
                (insertAt 2 different parts)
      _ -> failWith "evaluate: no clause applies"

    insertAt i x xs = take i xs <> [x] <> drop i xs

    leaf v at = pure (Plan v (AtLeast 0) at)

    -- An evaluation at the same depth as the parts it rests on.
    node parts v conclude = do
      d <- together parts
      pure (Plan v d (\k -> traverse (\p -> p.at k) parts >>= conclude k))

    together parts = case nub [k | p <- parts, Exactly k <- [p.depth]] of
      [] -> pure (AtLeast (maximum (0 : [n | p <- parts, AtLeast n <- [p.depth]])))
      [k] -> pure (Exactly k)
      _ -> failWith "evaluate: known evaluations at different depths"

    deeper = \case
      AtLeast n -> AtLeast (n + 1)
      Exactly k -> Exactly (Succ k)

    isNotPair t = case (t, find ((== instantiate t notPair) . (.concl)) known) of
      (_, Just fact) -> pure fact
      (Atom _, Nothing) -> do
        let eq = Equal t (free "$x" :. free "$y")
        assume eq >>= rule . Clash >>= impI eq >>= allI "$y" >>= allI "$x"
      _ -> failWith "evaluate: splitting a value not known to be an atom"

    distinct x y = case find ((== Imp (Equal x y) Bot) . (.concl)) known of
      Just fact -> pure fact
      Nothing ->
        assume (Equal x y) >>= decompose >>= \case
          Refuted bot -> impI (Equal x y) bot
          Equations _ -> failWith "evaluate: comparing values not known to differ"
