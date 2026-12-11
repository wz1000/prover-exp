-- | Reasoning about evaluation.
module Tactic.Eval
  ( evalBy
  , Leaf (..)
  , symex
  , adapt
  , adaptTerm
  , evaluations
  , absurdity
  , Deepening (..)
  , unaided
  , evaluate
  , evaluateAtSomeDepth
  ) where

import Control.Monad (foldM)
import Data.Foldable (find)
import Data.List (nub, nubBy, partition)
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
-- facts and in the goal, except the @rigid@ ones. An evaluation of
-- @frozen@ code is left as it is: the body of a function, to stop at
-- its calls. A given fact is exempt, and if it is a call so is the body
-- called, that a function can be taken through one call of itself.
symex :: Int -> [Name] -> [Tm0] -> Fm0 -> [Thm] -> (Leaf -> Tactic Thm) -> Tactic Thm
symex depth rigid frozen goal0 initial use = go goal0 [] (map ((depth, True),) initial)
  where
    invertible ((n, exempt), thm) = case thm.concl of
      Eval _ _ code _ | exempt || code `notElem` frozen, decided n code -> Just ((n, exempt), thm)
      _ -> Nothing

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
            result <- go (instantiate t motive) (eq : learned) (map (spent,) es' <> rest')
            if x `Set.member` freeVars goal
              then sym eq >>= \back -> rule (Subst motive back result)
              else pure result
          Nothing ->
            firstJust absurdity (map snd rest) >>= \case
              Just bot -> exFalso goal bot
              Nothing -> case pickJust invertible rest of
                Nothing -> use (Leaf (es <> map snd rest) (reverse learned) goal)
                Just (((n, exempt), evaluation), others) ->
                  casesOf evaluation goal $ \c -> do
                    let applied = c.clause == "app"
                        n' = if applied then n - 1 else n
                        -- Of an application's premises the body is last.
                        marks = if applied && exempt then [False, False, True] else repeat False
                        premises = zipWith (\mark p -> ((n', mark), p)) marks c.premises
                    go goal learned (map (spent,) (c.equations <> es) <> premises <> others)

    spent = (0, False)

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

-- | Whether code says which clauses can have evaluated it, with so many
-- applications still to be gone through.
decided :: Int -> Tm0 -> Bool
decided n = \case
  CVar Zero -> True
  CVar (Succ _) -> True
  CQuote _ -> True
  CPair _ _ -> True
  CLam _ _ -> True
  CLet _ _ -> True
  CSplit{} -> True
  CEq{} -> True
  CApp _ _ -> n > 0
  -- An atom is not code: no clause, so no such evaluation.
  Atom _ -> True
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

-- | Theorems that let a known evaluation be used where its own depth
-- would not do. Without them it is used at that depth or not at all.
data Deepening = Deepening
  { deeper :: Maybe Thm
  -- ^ @∀k c r v. Eval k r c v → Eval (S :: k) r c v@
  , meet :: Maybe Thm
  -- ^ @∀k j. ∃m. (∀c r v. Eval k r c v → Eval m r c v) ∧ (∀c r v. Eval j r c v → Eval m r c v)@
  }

unaided :: Deepening
unaided = Deepening Nothing Nothing

-- | Where the known evaluations that a plan rests on are to be had: each
-- so many successors over one base depth.
data Aligned = Aligned
  { base :: Tm0
  , placed :: [(Fm0, (Int, Thm))]
  -- ^ By the statement of the evaluation as it was known.
  , deepening :: Deepening
  }

-- | How code evaluates, short of the depth.
data Plan = Plan
  { value :: Tm0
  , uses :: [Thm]
  -- ^ The known evaluations it rests on.
  , need :: Aligned -> Int
  -- ^ The fewest successors over the base at which it can be had.
  , at :: Aligned -> Int -> Tactic Thm
  }

over :: Aligned -> Int -> Tm0
over a n = iterate Succ a.base !! n

-- | A depth as successors over what is not one.
successors :: Tm0 -> (Int, Tm0)
successors = \case
  Succ k -> let (n, b) = successors k in (n + 1, b)
  b -> (0, b)

depthOf :: Thm -> Tm0
depthOf thm = case thm.concl of
  Eval k _ _ _ -> k
  _ -> Zero

-- | Evaluate code forwards to a theorem @Eval depth env code value@.
--
-- A known evaluation is used wherever it applies. Elsewhere the code and
-- environment must be explicit enough to decide each step; the denials
-- that a comparison or a split of an unknown value needs are also looked
-- up among the known facts.
evaluate :: Deepening -> [Thm] -> Tm0 -> Tm0 -> Tm0 -> Tactic Thm
evaluate deepening known k env code = do
  p <- plan known env code
  let (n, b) = successors k
      a = Aligned b (over' b known) deepening
  if p.need a > n
    then failWith "evaluate: that depth is not enough"
    else p.at a n

-- | 'evaluate', at the least depth that will do, which may be one found
-- for the purpose: the evaluation is handed on, not returned.
evaluateAtSomeDepth :: Deepening -> [Thm] -> Tm0 -> Tm0 -> (Thm -> Tactic Thm) -> Tactic Thm
evaluateAtSomeDepth deepening known env code use = do
  p <- plan known env code
  aligned deepening known (nubBy (\x y -> x.concl == y.concl) p.uses) $ \a ->
    p.at a (p.need a) >>= use

-- | The known evaluations at depths over a base, each with how far over.
over' :: Tm0 -> [Thm] -> [(Fm0, (Int, Thm))]
over' b known =
  [ (thm.concl, (o, thm))
  | thm <- known
  , Eval k _ _ _ <- [thm.concl]
  , let (o, b') = successors k
  , b' == b
  ]

-- | Bring the evaluations a plan uses under one base depth: as they are
-- if they share it, else carried to a depth they are all within.
aligned :: Deepening -> [Thm] -> [Thm] -> (Aligned -> Tactic Thm) -> Tactic Thm
aligned deepening known facts use = case (nub (map (snd . successors . depthOf) facts), deepening.meet, facts) of
  ([], _, _) -> use (Aligned Zero (over' Zero known) deepening)
  ([b], _, _) -> use (Aligned b (over' b known) deepening)
  (_, Just lemma, first : rest) -> go lemma (depthOf first) [(first.concl, first)] rest
  _ -> failWith "evaluate: known evaluations at different depths"
  where
    go _ m done [] = use (Aligned m [(c, (0, thm)) | (c, thm) <- done] deepening)
    go lemma m done (next : rest) = do
      both <- allE m lemma >>= allE (depthOf next)
      exE both $ \m' withins ->
        conjuncts 2 withins >>= \case
          [fromM, fromNext] -> do
            moved <- traverse (traverse (carry fromM)) done
            new <- carry fromNext next
            go lemma m' ((next.concl, new) : moved) rest
          _ -> failWith "evaluate: depths_meet is not what it should be"
    carry within thm = case thm.concl of
      Eval _ r c v -> foldM (flip allE) within [c, r, v] >>= (`mp` thm)
      _ -> pure thm

plan :: [Thm] -> Tm0 -> Tm0 -> Tactic Plan
plan known = go
  where
    go r code = case [(thm, v) | thm <- known, Eval _ r' code' v <- [thm.concl], r' == r, code' == code] of
      (thm, v) : _ -> pure (Plan v [thm] (\a -> maybe 0 fst (lookup thm.concl a.placed)) (had thm r code))
      [] -> byClauses r code

    -- A known evaluation where it is placed, deeper by the theorem that
    -- it can be had deeper, or failing that by the clauses again.
    had thm r code a n = case (lookup thm.concl a.placed, a.deepening.deeper) of
      (Just (o, there), _) | n == o -> pure there
      (Just (o, there), Just lemma) | n > o -> foldM (\t _ -> deepen lemma t) there [o + 1 .. n]
      _ -> byClauses r code >>= \p -> p.at a n

    deepen lemma thm = case thm.concl of
      Eval k r c v -> foldM (flip allE) lemma [k, c, r, v] >>= (`mp` thm)
      _ -> pure thm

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
            let parts = [function, argument, body]
                applied al n
                  | n >= 1 =
                      traverse (\p -> p.at al (n - 1)) parts
                        >>= evalBy "app" [over al (n - 1), r, f, a, s, b, argument.value, body.value]
                  | otherwise = failWith "evaluate: an application needs a depth of at least one"
            pure (Plan body.value (concatMap (.uses) parts) (\al -> 1 + least parts al) applied)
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

    leaf v conclude = pure (Plan v [] (const 0) (\al n -> conclude (over al n)))

    -- An evaluation at the same depth as the parts it rests on.
    node parts v conclude =
      pure . Plan v (concatMap (.uses) parts) (least parts) $ \al n ->
        traverse (\p -> p.at al n) parts >>= conclude (over al n)

    least parts al = maximum (0 : map (\p -> p.need al) parts)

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
