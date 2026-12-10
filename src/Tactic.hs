-- | Derived rules of the logic. Nothing here is trusted: every theorem is
-- made by 'Kernel.Thm.by'.
module Tactic
  ( Tactic
  , runTactic
  , Failure (..)
  , failure
  , failWith
  , fresh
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
  , exEs
  , refl
  , sym
  , rewrite
  , Decomposed (..)
  , decompose
  , decomposeAll
  , strengthen
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, put)
import Data.Bifunctor (first)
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

failure :: Failure -> Doc ann
failure = \case
  Rejected e -> Pretty.kernelError e
  Failed message -> pretty message

newtype Tactic a = Tactic (StateT Int (Either Failure) a)
  deriving newtype (Functor, Applicative, Monad)

instance MonadFail Tactic where
  fail = failWith . Text.pack

runTactic :: Tactic a -> Either Failure a
runTactic (Tactic m) = evalStateT m 0

failWith :: Text -> Tactic a
failWith = Tactic . lift . Left . Failed

-- | A variable name not handed out before.
fresh :: Name -> Tactic Name
fresh hint = Tactic $ do
  n <- get
  put (n + 1)
  pure (Text.takeWhile (/= '#') hint <> "#" <> Text.pack (show n))

rule :: Rule Thm -> Tactic Thm
rule = Tactic . lift . first Rejected . by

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
    fromLeft <- assume p >>= left
    fromRight <- assume q >>= right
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
  Ex (Hint hint) body -> do
    x <- fresh hint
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
  Equal s _ -> do
    z <- fresh "z"
    refl s >>= rule . Subst (abstract z (Equal (free z) s)) eq
  _ -> failWith "sym: not an equation"

-- | Replace every occurrence of the equation's left side by its right.
rewrite :: Thm -> Thm -> Tactic Thm
rewrite eq thm = case eq.concl of
  Equal s _ -> do
    z <- fresh "z"
    let replaced = replace s z thm.concl
    if z `Set.member` freeVars replaced
      then rule (Subst (abstract z replaced) eq thm)
      else pure thm
  _ -> failWith "rewrite: not an equation"

replace :: Tm0 -> Name -> Fm ctx -> Fm ctx
replace s z = go
  where
    go :: Fm c -> Fm c
    go = \case
      Equal a b -> Equal (tm a) (tm b)
      Eval k r c v -> Eval (tm k) (tm r) (tm c) (tm v)
      Bot -> Bot
      And p q -> And (go p) (go q)
      Or p q -> Or (go p) (go q)
      Imp p q -> Imp (go p) (go q)
      All h p -> All h (go p)
      Ex h p -> Ex h (go p)
    tm :: Tm c -> Tm c
    tm t
      | strengthen t == Just s = free z
      | l :. r <- t = tm l :. tm r
      | otherwise = t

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
