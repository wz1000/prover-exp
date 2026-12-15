-- | Derived rules. Every theorem is made by 'Kernel.Thm.byWith'.
module Tactic
  ( Tactic
  , runTactic
  , runTacticWith
  , Lemmas
  , runWithLemmas
  , Failure (..)
  , failure
  , failWith
  , orElse
  , explaining
  , count
  , counting
  , fresh
  , claim
  , namesInUse
  , locally
  , remembered
  , rule
  , assume
  , impI
  , mp
  , andE1
  , andE2
  , conj
  , conjuncts
  , orE
  , exFalso
  , allI
  , allE
  , exI
  , exE
  , exEAs
  , exEs
  , refl
  , sym
  , rewrite
  , occurrences
  , Decomposed (..)
  , decompose
  , decomposeAll
  , strengthen
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT (..), get, put)
import Data.Bifunctor (first)
import Data.Char (isDigit)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Prettyprinter (Doc, pretty)

import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Pretty qualified

data Failure
  = Rejected Error
  | Failed Text
  | -- | A failure that has been explained and needs no more said.
    Reported Text

failure :: Failure -> Doc ann
failure = \case
  Rejected e -> Pretty.kernelError e
  Failed message -> pretty message
  Reported message -> pretty message

newtype Lemmas = Lemmas (Map (Logic, Text) Thm)
  deriving newtype (Semigroup, Monoid)

data Progress = Progress
  { logic :: Logic
  , names :: Set Name
  -- ^ The variable names in use.
  , counted :: Int
  , kept :: !Lemmas
  -- ^ Theorems proved once to be used many times.
  }

-- | A proof in progress.
newtype Tactic a = Tactic (StateT Progress (Either Failure) a)
  deriving newtype (Functor, Applicative, Monad)

instance MonadFail Tactic where
  fail = failWith . Text.pack

runTactic :: Tactic a -> Either Failure a
runTactic = runTacticWith defaultLogic

runTacticWith :: Logic -> Tactic a -> Either Failure a
runTacticWith logic = fmap fst . runWithLemmas logic mempty

runWithLemmas :: Logic -> Lemmas -> Tactic a -> Either Failure (a, Lemmas)
runWithLemmas logic known (Tactic m) = do
  (a, s) <- runStateT m (Progress logic mempty 0 known)
  pure (a, s.kept)

-- | A theorem that depends on nothing around it, proved the first time
-- it is asked for under the name and kept for the times after. Its proof
-- is cited by the name, so the name must say what the theorem is.
remembered :: Text -> Tactic Thm -> Tactic Thm
remembered name prove = Tactic $ do
  s <- get
  let Lemmas known = s.kept
      key = (s.logic, name)
  case Map.lookup key known of
    Just thm -> pure thm
    Nothing -> do
      (thm, Lemmas more) <- lift (runWithLemmas s.logic s.kept (prove >>= rule . Cited name))
      if null thm.hyps && null (freeVars thm.concl)
        then thm <$ put s{kept = Lemmas (Map.insert key thm more)}
        else lift (Left (Failed ("cannot share open lemma " <> name)))

failWith :: Text -> Tactic a
failWith = Tactic . lift . Left . Failed

-- | The second proof, if the first fails.
orElse :: Tactic a -> Tactic a -> Tactic a
orElse (Tactic a) (Tactic b) =
  Tactic (StateT (\s -> either (const (runStateT b s)) Right (runStateT a s)))

-- | Say what a failure was a failure of, unless that has been said.
explaining :: (Text -> Text) -> Tactic a -> Tactic a
explaining more (Tactic m) = Tactic (StateT (first explain . runStateT m))
  where
    explain = \case
      Failed message -> Reported (more message)
      Rejected e -> Reported (more (Pretty.render (Pretty.kernelError e)))
      Reported message -> Reported message

-- | Count one.
count :: Tactic Int
count = Tactic $ do
  s <- get
  put s{counted = s.counted + 1}
  pure s.counted

-- | A proof, and how much it counted.
counting :: Tactic a -> Tactic (a, Int)
counting (Tactic m) = Tactic $ do
  before <- get
  put before{counted = 0}
  result <- m
  after <- get
  put after{counted = before.counted}
  pure (result, after.counted)

-- | A variable name not in use: the hint, or the hint and a number.
fresh :: Name -> Tactic Name
fresh hint = Tactic $ do
  s <- get
  let stem = Text.dropWhileEnd isDigit hint
      numbered n
        | candidate `Set.member` s.names = numbered (n + 1)
        | otherwise = candidate
        where
          candidate = stem <> Text.pack (show (n :: Int))
      name = if hint `Set.member` s.names then numbered 1 else hint
  put s{names = Set.insert name s.names}
  pure name

-- | Take a particular variable name into use.
claim :: Name -> Tactic ()
claim name = Tactic $ do
  s <- get
  if name `Set.member` s.names
    then lift (Left (Failed ("the name " <> name <> " is already in use")))
    else put s{names = Set.insert name s.names}

namesInUse :: Tactic (Set Name)
namesInUse = Tactic ((.names) <$> get)

-- | A proof that leaves the names in use as it found them, so that the
-- next branch can use the same ones.
locally :: Tactic a -> Tactic a
locally (Tactic m) = Tactic $ do
  before <- get
  result <- m
  after <- get
  put after{names = before.names}
  pure result

rule :: Rule Thm -> Tactic Thm
rule r = Tactic $ do
  s <- get
  lift (first Rejected (byWith s.logic r))

assume :: Fm0 -> Tactic Thm
assume = rule . Assume

impI :: Fm0 -> Thm -> Tactic Thm
impI p = rule . ImpI p

mp :: Thm -> Thm -> Tactic Thm
mp implication = rule . ImpE implication

andE1, andE2 :: Thm -> Tactic Thm
andE1 = rule . AndE1
andE2 = rule . AndE2

-- | A right-nested conjunction of the given theorems.
conj :: [Thm] -> Tactic Thm
conj = \case
  [] -> failWith "conj: nothing to conjoin"
  [thm] -> pure thm
  thm : thms -> conj thms >>= rule . AndI thm

-- | The parts of a right-nested conjunction of the given length.
conjuncts :: Int -> Thm -> Tactic [Thm]
conjuncts n thm
  | n <= 1 = pure [thm]
  | otherwise = (:) <$> andE1 thm <*> (andE2 thm >>= conjuncts (n - 1))

-- | Reason by cases on a disjunction.
orE :: Thm -> (Thm -> Tactic Thm) -> (Thm -> Tactic Thm) -> Tactic Thm
orE disjunction left right = case disjunction.concl of
  Or p q -> do
    fromLeft <- locally (assume p >>= left)
    fromRight <- locally (assume q >>= right)
    rule (OrE disjunction fromLeft fromRight)
  _ -> failWith "orE: not a disjunction"

exFalso :: Fm0 -> Thm -> Tactic Thm
exFalso goal = rule . BotE goal

allI :: Name -> Thm -> Tactic Thm
allI x = rule . AllI x

allE :: Tm0 -> Thm -> Tactic Thm
allE t = rule . AllE t

-- | Prove a nested existential, given witnesses and a proof of its body.
exI :: Fm0 -> [Tm0] -> Thm -> Tactic Thm
exI target witnesses thm = case (target, witnesses) of
  (_, []) -> pure thm
  (Ex hint body, t : ts) -> exI (instantiate t body) ts thm >>= rule . ExI hint body t
  _ -> failWith "exI: more witnesses than quantifiers"

-- | Use an existential: the continuation gets a fresh variable standing
-- for the witness and the fact about it, and must not let it escape.
exE :: Thm -> (Tm0 -> Thm -> Tactic Thm) -> Tactic Thm
exE existential use = case existential.concl of
  Ex (Hint hint) _ -> fresh hint >>= \x -> exEAs x existential use
  _ -> failWith "exE: not an existential"

-- | 'exE' with the variable's name given. The name must be in use
-- already, and for nothing else.
exEAs :: Name -> Thm -> (Tm0 -> Thm -> Tactic Thm) -> Tactic Thm
exEAs x existential use = case existential.concl of
  Ex _ body -> do
    result <- assume (instantiate (free x) body) >>= use (free x)
    rule (ExE x existential result)
  _ -> failWith "exE: not an existential"

exEs :: Int -> Thm -> ([Tm0] -> Thm -> Tactic Thm) -> Tactic Thm
exEs n thm use
  | n <= 0 = use [] thm
  | otherwise = exE thm $ \x body -> exEs (n - 1) body (use . (x :))

refl :: Tm0 -> Tactic Thm
refl = rule . Refl

sym :: Thm -> Tactic Thm
sym eq = case eq.concl of
  Equal s _ -> refl s >>= rule . Subst (abstract hole (Equal (free hole) s)) eq
  _ -> failWith "sym: not an equation"

-- | A name for the place a motive abstracts. No variable has it.
hole :: Name
hole = "$hole"

-- | Replace every occurrence of the equation's left side by its right.
rewrite :: Thm -> Thm -> Tactic Thm
rewrite eq thm = case eq.concl of
  Equal s _ -> maybe (pure thm) (\motive -> rule (Subst motive eq thm)) (occurrences s thm.concl)
  _ -> failWith "rewrite: not an equation"

-- | The formula with every occurrence of the term abstracted, if it has
-- any.
occurrences :: Tm0 -> Fm0 -> Maybe Fm1
occurrences s p
  | mentions hole replaced = Just (abstract hole replaced)
  | otherwise = Nothing
  where
    replaced = replace s hole p

replace :: Tm0 -> Name -> Fm ctx -> Fm ctx
replace s z = go
  where
    go :: Fm c -> Fm c
    go = \case
      Equal a b -> Equal (tm a) (tm b)
      Atomic p ts -> Atomic p (map tm ts)
      Bot -> Bot
      And p q -> And (go p) (go q)
      Or p q -> Or (go p) (go q)
      Imp p q -> Imp (go p) (go q)
      All h p -> All h (go p)
      Ex h p -> Ex h (go p)
    tm :: Tm c -> Tm c
    tm t
      | is s t = free z
      | open, null t = t
      | l :. r <- t = tm l :. tm r
      | otherwise = t
    -- With a variable in it, it is in no tree without one.
    open = not (null s)
    -- The same tree, which one with a bound variable is not.
    is :: Tm0 -> Tm c -> Bool
    is (Symbol a) (Symbol b) = a == b
    is (l :. r) (l' :. r') = is l l' && is r r'
    is (Var (Free x)) (Var (Free y)) = x == y
    is _ _ = False

-- | A term that mentions no bound variable.
strengthen :: Tm ctx -> Maybe Tm0
strengthen = traverse $ \case
  Bound _ -> Nothing
  Free x -> Just (Free x)

data Decomposed
  = -- | The equations cannot hold: a proof of falsity from them.
    Refuted Thm
  | -- | Equivalent equations, none between two pairs or two atoms.
    Equations [Thm]

decompose :: Thm -> Tactic Decomposed
decompose eq = case eq.concl of
  Equal s t | s == t -> pure (Equations [])
  Equal (_ :. _) (_ :. _) ->
    rule (PairInj1 eq) >>= decompose >>= \case
      Refuted bot -> pure (Refuted bot)
      Equations ls ->
        rule (PairInj2 eq) >>= decompose >>= \case
          Refuted bot -> pure (Refuted bot)
          Equations rs -> pure (Equations (ls <> rs))
  Equal (Var _) _ -> pure (Equations [eq])
  Equal _ (Var _) -> pure (Equations [eq])
  Equal _ _ -> Refuted <$> rule (Clash eq)
  _ -> failWith "decompose: not an equation"

decomposeAll :: [Thm] -> Tactic Decomposed
decomposeAll = \case
  [] -> pure (Equations [])
  eq : eqs ->
    decompose eq >>= \case
      Refuted bot -> pure (Refuted bot)
      Equations es ->
        decomposeAll eqs >>= \case
          Refuted bot -> pure (Refuted bot)
          Equations rest -> pure (Equations (es <> rest))
