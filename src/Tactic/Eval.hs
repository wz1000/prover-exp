-- | Reasoning about evaluation, by the clauses of "Kernel.Evaluation".
module Tactic.Eval
  ( evalBy
  , Case (..)
  , evalCases
  , Leaf (..)
  , symex
  , adapt
  , adaptTerm
  , evaluations
  , evaluate
  ) where

import Control.Monad (foldM)
import Data.Foldable (find)
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import DeBruijn (absurdIdx, pattern I1, pattern IZ)

import Kernel.Code
import Kernel.Evaluation
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Tactic

-- | Conclude an evaluation by the named clause, given values for its
-- variables in order and proofs of its premises.
evalBy :: Text -> [Tm0] -> [Thm] -> Tactic Thm
evalBy name args premises = do
  (position, c) <- case filter ((== name) . (.name) . snd) (zip [0 ..] clauses) of
    [found] -> pure found
    _ -> failWith ("evalBy: no clause " <> name)
  if length args == length c.vars
    then pure ()
    else failWith ("evalBy: wrong number of variables for " <> name)
  let values = Map.fromList (zip c.vars args)
      at t =
        t >>= \case
          Bound i -> absurdIdx i
          Free x -> Map.findWithDefault (free x) x values
      (k, r, cd, v) = (at c.index, at c.env, at c.code, at c.value)
  unfolded <- inject position (length clauses) (unfoldEval k r cd v) $ \disjunct -> do
    equations <- traverse refl [k, r, cd, v]
    conj (equations <> premises) >>= exI disjunct args
  rule (EvalFold k r cd v unfolded)

-- | Prove a right-nested disjunction of @n@ parts from its @i@th.
inject :: Int -> Int -> Fm0 -> (Fm0 -> Tactic Thm) -> Tactic Thm
inject i n target prove = case target of
  _ | n == 1 -> prove target
  Or p q
    | i == 0 -> prove p >>= \thm -> rule (OrI1 thm q)
    | otherwise -> inject (i - 1) (n - 1) q prove >>= rule . OrI2 p
  _ -> failWith "inject: not a disjunction"

-- | One way an evaluation can have come about.
data Case = Case
  { clause :: Text
  , values :: [Tm0]
  -- ^ Fresh variables standing for the clause's own, in its order.
  , premises :: [Thm]
  , equations :: [Thm]
  -- ^ Between the arguments of the evaluation and the clause's patterns.
  }

-- | Reason by cases on the clause that produced an evaluation. Clauses
-- whose patterns cannot match are dismissed.
evalCases :: Thm -> Fm0 -> (Case -> Tactic Thm) -> Tactic Thm
evalCases evaluation goal use = rule (EvalUnfold evaluation) >>= go clauses
  where
    go cs disjunction = case cs of
      [] -> failWith "evalCases: no clauses"
      [c] -> one c disjunction
      c : rest -> orE disjunction (one c) (go rest)
    one c disjunct =
      exEs (length c.vars) disjunct $ \values body ->
        conjuncts (4 + length c.premises) body >>= \case
          index : env : code : value : premises ->
            decomposeAll [code, env, index, value] >>= \case
              Refuted bot -> exFalso goal bot
              Equations equations -> use (Case c.name values premises equations)
          _ -> failWith "evalCases: malformed clause"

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
                  evalCases evaluation goal $ \c -> do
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

-- | Evaluate code forwards to a theorem @Eval index env code value@.
--
-- A known evaluation is used wherever it applies. Elsewhere the code and
-- environment must be explicit enough to decide each step; the denials
-- that a comparison or a split of an unknown value needs are also looked
-- up among the known facts.
evaluate :: [Thm] -> Tm0 -> Tm0 -> Tm0 -> Tactic Thm
evaluate known = go
  where
    go k r code = maybe (byClause k r code) pure (find (evaluates k r code) known)

    byClause k r code = case code of
      CVar Zero | u :. rest <- r -> evalBy "var-here" [k, u, rest] []
      CVar (Succ n) | u :. rest <- r -> do
        (inner, v) <- valued (go k rest (CVar n))
        evalBy "var-there" [k, u, rest, n, v] [inner]
      CQuote v -> evalBy "quote" [k, r, v] []
      CPair a b -> do
        (left, x) <- valued (go k r a)
        (right, y) <- valued (go k r b)
        evalBy "pair" [k, r, a, b, x, y] [left, right]
      CLam e b -> do
        (captured, s) <- valued (go k r e)
        evalBy "lam" [k, r, e, b, s] [captured]
      CApp f a | Succ k' <- k -> do
        (function, closure) <- valued (go k' r f)
        (argument, u) <- valued (go k' r a)
        case closure of
          Clo s b -> do
            (body, v) <- valued (go k' (u :. s) b)
            evalBy "app" [k', r, f, a, s, b, u, v] [function, argument, body]
          _ -> failWith "evaluate: applying something not known to be a closure"
      CLet a b -> do
        (definition, u) <- valued (go k r a)
        (body, v) <- valued (go k (u :. r) b)
        evalBy "let" [k, r, a, b, u, v] [definition, body]
      CSplit s a b -> do
        (scrutinee, sv) <- valued (go k r s)
        case sv of
          x :. y -> do
            (branch, v) <- valued (go k (x :. y :. r) a)
            evalBy "split-pair" [k, r, s, a, b, x, y, v] [scrutinee, branch]
          _ -> do
            atomic <- isNotPair sv
            (branch, v) <- valued (go k r b)
            evalBy "split-atom" [k, r, s, a, b, sv, v] [scrutinee, atomic, branch]
      CEq a b t e -> do
        (left, x) <- valued (go k r a)
        (right, y) <- valued (go k r b)
        if x == y
          then do
            (branch, v) <- valued (go k r t)
            evalBy "eq-same" [k, r, a, b, t, e, x, v] [left, right, branch]
          else do
            different <- distinct x y
            (branch, v) <- valued (go k r e)
            evalBy "eq-different" [k, r, a, b, t, e, x, y, v] [left, right, different, branch]
      _ -> failWith "evaluate: no clause applies"

    valued tactic = do
      thm <- tactic
      case thm.concl of
        Eval _ _ _ v -> pure (thm, v)
        _ -> failWith "evaluate: not an evaluation"

    evaluates k r code thm = case thm.concl of
      Eval k' r' code' _ -> (k', r', code') == (k, r, code)
      _ -> False

    isNotPair t = case (t, find ((== instantiate t notPair) . (.concl)) known) of
      (_, Just fact) -> pure fact
      (Atom _, Nothing) -> do
        x <- fresh "x"
        y <- fresh "y"
        let eq = Equal t (free x :. free y)
        assume eq >>= rule . Clash >>= impI eq >>= allI y >>= allI x
      _ -> failWith "evaluate: splitting a value not known to be an atom"

    distinct x y = case find ((== Imp (Equal x y) Bot) . (.concl)) known of
      Just fact -> pure fact
      Nothing ->
        assume (Equal x y) >>= decompose >>= \case
          Refuted bot -> impI (Equal x y) bot
          Equations _ -> failWith "evaluate: comparing values not known to differ"

