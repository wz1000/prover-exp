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
  , evaluateByCases
  , calledBody
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT, runExceptT, throwE)
import Data.Foldable (find)
import Data.List (nub, nubBy, partition)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import DeBruijn (pattern I1, pattern I2, pattern IZ)

import Kernel.Code
import Kernel.Definition (Clause (..), clauses, unfold)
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
-- called, that a function can be taken through one call of itself;
-- unless the code is also @sealed@, which nothing opens.
symex :: Int -> [Name] -> [Tm0] -> [Tm0] -> Fm0 -> [Thm] -> (Leaf -> Tactic Thm) -> Tactic Thm
symex = symexWith True

-- | 'symex', with or without the short ways, which use it themselves.
symexWith
  :: Bool -> Int -> [Name] -> [Tm0] -> [Tm0] -> Fm0 -> [Thm] -> (Leaf -> Tactic Thm) -> Tactic Thm
symexWith short depth rigid frozen sealed goal0 initial use =
  go goal0 [] (map (held (depth, True)) initial)
  where
    -- A variable looked up in an environment that has a place for it:
    -- what it is, by 'lookedUp', in place of a step for each place.
    variable (_, (thm, _)) = case thm.concl of
      Eval k env (CVar index) v
        | short
        , Just n <- unNumeral index
        , Just (entries, rest) <- places (n + 1) env ->
            Just (lookedUp n >>= \lemma -> foldM (flip allE) lemma ([k] <> entries <> [rest, v]) >>= (`mp` thm))
      _ -> Nothing
    places :: Int -> Tm0 -> Maybe ([Tm0], Tm0)
    places 0 env = Just ([], env)
    places n (x :. env) = (\(xs, rest) -> (x : xs, rest)) <$> places (n - 1) env
    places _ _ = Nothing

    -- A fact is held with the variables it mentions, so that one that
    -- does not mention a variable is not gone through to replace it.
    held mark thm = (mark, (thm, freeVars thm.concl))
    fact = fst . snd

    invertible ((n, exempt), (thm, _)) = case thm.concl of
      Eval _ _ code _
        | code `notElem` sealed
        , exempt || code `notElem` frozen
        , decided n code ->
            Just ((n, exempt), thm)
      _ -> Nothing

    go goal learned facts = do
      let (equations, rest) = partition (isEquation . fact) facts
      decomposeAll (map fact equations) >>= \case
        Refuted bot -> exFalso goal bot
        Equations es -> case pickJust (orient rigid) es of
          Just (orientation, others) -> do
            (x, t, eq) <- orientation
            es' <- traverse (rewrite eq) others
            let replaced entry@(mark, (thm, vars))
                  | x `Set.member` vars =
                      (\thm' -> (mark, (thm', Set.delete x vars <> termFreeVars t))) <$> rewrite eq thm
                  | otherwise = pure entry
            rest' <- traverse replaced rest
            let motive = abstract x goal
            result <- go (instantiate t motive) (eq : learned) (map (held spent) es' <> rest')
            if x `Set.member` freeVars goal
              then sym eq >>= \back -> rule (Subst motive back result)
              else pure result
          Nothing ->
            firstJust absurdity (map fact rest) >>= \case
              Just bot -> exFalso goal bot
              Nothing -> case (pickJust variable rest, pickJust invertible rest) of
                (Just (found, others), _) ->
                  found >>= \eq -> go goal learned (held spent eq : map (held spent) es <> others)
                (Nothing, Nothing) -> use (Leaf (es <> map fact rest) (reverse learned) goal)
                (Nothing, Just (((n, exempt), evaluation), others)) ->
                  (if short then casesOfForm else casesOf) evaluation goal $ \c -> do
                    let applied = c.clause == "app"
                        n' = if applied then n - 1 else n
                        -- Of an application's premises the body is last.
                        marks = if applied && exempt then [False, False, True] else repeat False
                        premises = zipWith (\mark p -> held (n', mark) p) marks c.premises
                    go goal learned (map (held spent) (c.equations <> es) <> premises <> others)

    spent = (0, False)

-- | 'casesOf' for an evaluation of code whose form is known. The clauses
-- that cannot apply to that form are set aside for the form over
-- variables, where they are small, and what is left is then taken at the
-- code itself.
casesOfForm :: Thm -> Fm0 -> (Case -> Tactic Thm) -> Tactic Thm
casesOfForm evaluation goal use = case evaluation.concl of
  Eval k r code v | Just (rebuild, parts) <- form code, Atom tag :. _ <- code -> do
    let k' = "$k"
        r' = "$r"
        ps = ["$c" <> Text.pack (show i) | i <- [1 .. length parts]]
        v' = "$v"
        actual = [free k', free r', rebuild (map free ps), free v']
        table = clauses Evaluates
        keeps c = not (or (zipWith clashes actual c.args))
        kept = filter keeps table
    -- The same for all code of the form, so proved once.
    lemma <- remembered ("clauses of " <> tag) $ do
      let disjuncts = spread (length table) (unfold Evaluates actual)
          reduced = case [d | (c, d) <- zip table disjuncts, keeps c] of
            [] -> Bot
            ds -> foldr1 Or ds
          positions = scanl (\j c -> if keeps c then j + 1 else j) (0 :: Int) table
          one (c, j) disjunct
            | keeps c = inject j (length kept) reduced (\_ -> pure disjunct)
            | otherwise =
                exEs (length c.vars) disjunct $ \_ body ->
                  conjuncts (4 + length c.premises) body >>= decomposeAll . take 4 >>= \case
                    Refuted bot -> exFalso reduced bot
                    Equations _ -> failWith "symex: a clause was wrongly set aside"
          narrow = \case
            [] -> \_ -> failWith "symex: no clauses"
            [entry] -> one entry
            entry : rest -> \disjunction -> orE disjunction (one entry) (narrow rest)
          run = Atomic Evaluates actual
      assumed <- assume run
      rule (Unfold assumed)
        >>= narrow (zip table positions)
        >>= impI run
        >>= \proved -> foldM (flip allI) proved (reverse ([k', r'] <> ps <> [v']))
    there <- foldM (flip allE) lemma ([k, r] <> parts <> [v]) >>= (`mp` evaluation)
    case kept of
      [] -> exFalso goal there
      _ -> overClauses 4 kept goal use there
  _ -> casesOf evaluation goal use
  where
    spread :: Int -> Fm0 -> [Fm0]
    spread n = \case
      Or p q | n > 1 -> p : spread (n - 1) q
      p -> [p]
    clashes :: Tm0 -> Tm0 -> Bool
    clashes (Symbol a) (Symbol b) = a /= b
    clashes (Atom _) (_ :. _) = True
    clashes (_ :. _) (Atom _) = True
    clashes (a :. b) (c :. d) = clashes a c || clashes b d
    clashes _ _ = False

-- | Code of a known form: the form, given what stands at its places, and
-- what stands at them.
form :: Tm0 -> Maybe ([Tm0] -> Tm0, [Tm0])
form code = case code of
  CQuote q -> Just (\case [q'] -> CQuote q'; _ -> code, [q])
  CPair a b -> two CPair a b
  CLam e b -> two CLam e b
  CApp f a -> two CApp f a
  CLet a b -> two CLet a b
  CSplit s a b -> Just (\case [s', a', b'] -> CSplit s' a' b'; _ -> code, [s, a, b])
  CEq a b t e -> Just (\case [a', b', t', e'] -> CEq a' b' t' e'; _ -> code, [a, b, t, e])
  _ -> Nothing
  where
    two make x y = Just (\case [x', y'] -> make x' y'; _ -> code, [x, y])

-- | @∀k x0 … xn r v. Eval k (x0 :: … :: xn :: r) (Var n) v → v = xn@.
-- Proved of variables, where each step is small, to be used of
-- environments that are not.
lookedUp :: Int -> Tactic Thm
lookedUp n = remembered ("variable " <> Text.pack (show n)) $ do
  k <- fresh "k"
  xs <- traverse (const (fresh "x")) [0 .. n]
  r <- fresh "r"
  v <- fresh "v"
  let env = foldr (\x rest -> free x :. rest) (free r) xs
      run = Eval (free k) env (CVar (numeral n)) (free v)
      identical leaf = case leaf.goal of
        Equal a b | a == b -> refl a
        _ -> failWith "symex: a variable was not looked up"
  assumed <- assume run
  symexWith False 0 [] [] [] (Equal (free v) (free (last xs))) [assumed] identical
    >>= impI run
    >>= \thm -> foldM (flip allI) thm (reverse ([k] <> xs <> [r, v]))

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
  { placed :: [(Fm0, (Int, Thm))]
  -- ^ By the statement of the evaluation as it was known.
  , deepening :: Deepening
  , depths :: [Tm0]
  -- ^ The base and its successors, each made once however often used.
  }

alignedAt :: Tm0 -> [(Fm0, (Int, Thm))] -> Deepening -> Aligned
alignedAt base known deepening = Aligned known deepening (iterate Succ base)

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
over a n = a.depths !! n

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
  p <- unstuck (plan [] known env code)
  let (n, b) = successors k
      a = alignedAt b (over' b known) deepening
  if p.need a > n
    then failWith "evaluate: that depth is not enough"
    else p.at a n

-- | 'evaluate', at the least depth that will do, which may be one found
-- for the purpose: the evaluation is handed on, not returned.
evaluateAtSomeDepth :: Deepening -> [Thm] -> Tm0 -> Tm0 -> (Thm -> Tactic Thm) -> Tactic Thm
evaluateAtSomeDepth deepening known env code use =
  unstuck (plan [] known env code) >>= \p -> atSomeDepth deepening known p use

atSomeDepth :: Deepening -> [Thm] -> Plan -> (Thm -> Tactic Thm) -> Tactic Thm
atSomeDepth deepening known p use =
  aligned deepening known (nubBy (\x y -> x.concl == y.concl) p.uses) $ \a ->
    p.at a (p.need a) >>= use

-- | For a call of a function that is given whole, whatever its arguments
-- evaluate to: the environment and the code that evaluating the call
-- comes to once the function has the last of them.
calledBody :: Tm0 -> Tactic (Maybe (Tm0, Tm0))
calledBody = \case
  CApp function argument | given function ->
    runExceptT ((,) <$> plan [] [] Nil function <*> plan [] [] Nil argument) >>= \case
      Right (f, a) | Clo s b <- f.value -> pure (Just (a.value :. s, b))
      _ -> pure Nothing
  _ -> pure Nothing
  where
    given = \case
      CQuote f@(Clo _ _) -> null f
      CApp function _ -> given function
      _ -> False

-- | Why code was not evaluated.
data Stuck
  = -- | A value to split, not known to be a pair or not to be.
    Unsplit Tm0
  | -- | Values to compare, not known to be the same or to differ.
    Uncompared Tm0 Tm0
  | -- | An environment and sealed code, with no evaluation of it known.
    Unentered Tm0 Tm0
  | Unevaluated Text

unstuck :: ExceptT Stuck Tactic a -> Tactic a
unstuck m =
  runExceptT m >>= \case
    Right done -> pure done
    Left why -> failWith . ("evaluate: " <>) $ case why of
      Unsplit _ -> "splitting a value not known to be an atom"
      Uncompared _ _ -> "comparing values not known to differ"
      Unentered _ _ -> "nothing is known of what a closed function returns here"
      Unevaluated what -> what

-- | Prove a goal that an evaluation of given code would prove, by cases
-- where the code splits or compares a value that does not decide which
-- way it goes: a variable is a pair or is not, and two trees are the
-- same or are not.
--
-- @evaluation@ says, of the goal as it stands, what environment and code
-- are to be evaluated, and how the goal follows from an evaluation of
-- them: given what is known in the case, and a way to have something
-- more proved there. A variable that a case makes equal to a tree is
-- replaced by it, in the goal and in what is known. Code that is
-- @sealed@ is not gone into: where no evaluation of it is known, the
-- goal is left to @use@, as is whatever more is to be proved in a case.
evaluateByCases
  :: Deepening
  -> [Tm0]
  -> (Fm0 -> Tactic (Tm0, Tm0, [Thm] -> (Fm0 -> Tactic Thm) -> Thm -> Tactic Thm))
  -> Fm0
  -> [Thm]
  -> (Leaf -> Tactic Thm)
  -> Tactic Thm
evaluateByCases deepening sealed evaluation goal0 known0 use = go (64 :: Int) goal0 [] [] known0
  where
    -- The facts found on the way are kept apart as well, for the leaf.
    go n goal learned found known
      | n <= 0 = failWith "evaluate: too many cases; is a function that calls itself to be closed?"
      | otherwise = do
          (env, code, conclude) <- evaluation goal
          let inCase wanted = use (Leaf (reverse found) (reverse learned) wanted)
          runExceptT (plan sealed known env code) >>= \case
            Right p -> atSomeDepth deepening known p (conclude known inCase)
            Left (Unsplit (Var (Free x))) -> do
              shape <- pairOrNot >>= allE (free x)
              orE
                shape
                ( \some -> exEs 2 some $ \parts eq -> case parts of
                    [a, b] ->
                      replacing goal found known x (a :. b) eq $ \goal' found' known' ->
                        go (n - 1) goal' (eq : learned) found' known'
                    _ -> failWith "evaluate: a pair has two parts"
                )
                (\none -> go (n - 1) goal learned (none : found) (none : known))
            Left (Uncompared a b) -> do
              sameOrNot <- rule (EqDec a b)
              orE
                sameOrNot
                ( \same ->
                    decompose same >>= \case
                      Refuted bot -> exFalso goal bot
                      Equations es -> equating n goal learned found known es
                )
                (\differ -> go (n - 1) goal learned (differ : found) (differ : known))
            Left (Unentered _ _) -> inCase goal
            Left why -> unstuck (throwE why)

    equating n goal learned found known = \case
      [] -> go (n - 1) goal learned found known
      first : rest -> case orient [] first of
        Nothing -> failWith "evaluate: two values are the same only if a tree is part of itself"
        Just orientation -> do
          (x, t, eq) <- orientation
          rest' <- traverse (rewrite eq) rest
          replacing goal found known x t eq $ \goal' found' known' ->
            decomposeAll rest' >>= \case
              Refuted bot -> exFalso goal' bot
              Equations es -> equating n goal' (eq : learned) found' known' es

    -- Go on with the variable replaced by what the equation says it is.
    replacing goal found known x t eq continue = do
      let motive = abstract x goal
          moved thm = if mentions x thm.concl then rewrite eq thm else pure thm
      found' <- traverse moved found
      known' <- traverse moved known
      result <- continue (instantiate t motive) found' known'
      if mentions x goal
        then sym eq >>= \back -> rule (Subst motive back result)
        else pure result

-- | @∀t. (∃a b. t = a :: b) ∨ ¬(∃a b. t = a :: b)@, the latter as
-- 'notPair' has it.
pairOrNot :: Tactic Thm
pairOrNot = locally $ do
  t <- fresh "t"
  l <- fresh "l"
  r <- fresh "r"
  let isPair = Ex "a" (Ex "b" (Equal (bound I2) (bound I1 :. bound IZ))) :: Fm1
      motive = Or isPair notPair
      both = free l :. free r
  atomCase <-
    assume (instantiate (free t) notPair)
      >>= rule . OrI2 (instantiate (free t) isPair)
      >>= impI (instantiate (free t) notPair)
      >>= allI t
  pairCase <-
    refl both
      >>= exI (instantiate both isPair) [free l, free r]
      >>= \some ->
        rule (OrI1 some (instantiate both notPair))
          >>= impI (instantiate (free r) motive)
          >>= impI (instantiate (free l) motive)
          >>= allI r
          >>= allI l
  rule (Induct motive atomCase pairCase)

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
  ([], _, _) -> use (alignedAt Zero (over' Zero known) deepening)
  ([b], _, _) -> use (alignedAt b (over' b known) deepening)
  (_, Just lemma, first : rest) -> go lemma (depthOf first) [(first.concl, first)] rest
  _ -> failWith "evaluate: known evaluations at different depths"
  where
    go _ m done [] = use (alignedAt m [(c, (0, thm)) | (c, thm) <- done] deepening)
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

-- | How the code evaluates in the environment: by a known evaluation
-- where there is one of it, and by the clauses elsewhere, though not
-- into code that is @sealed@. If the code is itself a call, the body of
-- the function called is gone into even so.
plan :: [Tm0] -> [Thm] -> Tm0 -> Tm0 -> ExceptT Stuck Tactic Plan
plan sealed known = orKnown (byClauses (orKnown (byClauses go)))
  where
    go = orKnown $ \r code ->
      if code `elem` sealed then throwE (Unentered r code) else byClauses go r code

    orKnown unknown r code =
      case [(thm, v) | thm <- known, Eval _ r' code' v <- [thm.concl], r' == r, code' == code] of
        (thm, v) : _ -> pure (Plan v [thm] (\a -> maybe 0 fst (lookup thm.concl a.placed)) (had thm r code))
        [] -> unknown r code

    -- A known evaluation where it is placed, deeper by the theorem that
    -- it can be had deeper, or failing that by the clauses again.
    had thm r code a n = case (lookup thm.concl a.placed, a.deepening.deeper) of
      (Just (o, there), _) | n == o -> pure there
      (Just (o, there), Just lemma) | n > o -> foldM (\t _ -> deepen lemma t) there [o + 1 .. n]
      _ -> unstuck (byClauses go r code) >>= \p -> p.at a n

    deepen lemma thm = case thm.concl of
      Eval k r c v -> foldM (flip allE) lemma [k, c, r, v] >>= (`mp` thm)
      _ -> pure thm

    -- By the clause for the code's form, a function's body by @called@.
    byClauses called r code = case code of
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
            body <- called (argument.value :. s) b
            let parts = [function, argument, body]
                applied al n
                  | n >= 1 =
                      traverse (\p -> p.at al (n - 1)) parts
                        >>= evalBy "app" [over al (n - 1), r, f, a, s, b, argument.value, body.value]
                  | otherwise = failWith "evaluate: an application needs a depth of at least one"
            pure (Plan body.value (concatMap (.uses) parts) (\al -> 1 + least parts al) applied)
          _ -> throwE (Unevaluated "applying something not known to be a closure")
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
      _ -> throwE (Unevaluated "no clause applies")

    insertAt i x xs = take i xs <> [x] <> drop i xs

    leaf v conclude = pure (Plan v [] (const 0) (\al n -> conclude (over al n)))

    -- An evaluation at the same depth as the parts it rests on.
    node parts v conclude =
      pure . Plan v (concatMap (.uses) parts) (least parts) $ \al n ->
        traverse (\p -> p.at al n) parts >>= conclude (over al n)

    least parts al = maximum (0 : map (\p -> p.need al) parts)

    isNotPair t = case (t, find ((== instantiate t notPair) . (.concl)) known) of
      (_, Just fact) -> pure fact
      (Atom _, Nothing) -> lift $ do
        let eq = Equal t (free "$x" :. free "$y")
        assume eq >>= rule . Clash >>= impI eq >>= allI "$y" >>= allI "$x"
      _ -> throwE (Unsplit t)

    distinct x y = case find ((== Imp (Equal x y) Bot) . (.concl)) known of
      Just fact -> pure fact
      Nothing ->
        lift (assume (Equal x y) >>= decompose) >>= \case
          Refuted bot -> lift (impI (Equal x y) bot)
          -- Or they differ in a part that is known to.
          Equations es -> case [(e, n) | e <- es, n <- known, n.concl == Imp e.concl Bot] of
            (e, denial) : _ -> lift (mp denial e >>= impI (Equal x y))
            [] -> throwE (Uncompared x y)
