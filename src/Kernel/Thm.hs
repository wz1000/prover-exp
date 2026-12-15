-- | The inference rules.
--
-- 'stepWith' applies one rule to the sequents of its premises.
-- 'byWith' builds a 'Thm' and records the least logic it needs.
-- 'checkWith' replays its 'Proof' in the selected logic.
module Kernel.Thm
  ( Logic (..)
  , defaultLogic
  , Rule (..)
  , Sequent (..)
  , Error (..)
  , step
  , stepWith
  , Proof (..)
  , check
  , checkWith
  , Thm
  , by
  , byWith
  ) where

import Control.Monad (when)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import DeBruijn (pattern I1, pattern IZ)
import GHC.Records (HasField (..))

import Kernel.Definition (arity, unfold)
import Kernel.Eval (eval)
import Kernel.Formula
import Kernel.Tree

data Logic = Base | WithMarkov
  deriving stock (Eq, Ord, Show)

defaultLogic :: Logic
defaultLogic = WithMarkov

-- | Intuitionistic first-order logic with equality, over trees.
--
-- Hypotheses are discharged by formula. A rule that binds a variable
-- names it, and the name must be fresh in the sense the rule requires.
data Rule r
  = Assume Fm0
  | ImpI Fm0 r
  | ImpE r r
  | AndI r r
  | AndE1 r
  | AndE2 r
  | OrI1 r Fm0
  | OrI2 Fm0 r
  | -- | A disjunction, then a proof from each disjunct.
    OrE r r r
  | BotE Fm0 r
  | AllI Name r
  | AllE Tm0 r
  | -- | The body of the existential, a witness, and a proof for it.
    ExI Hint Fm1 Tm0 r
  | -- | An existential, then a proof from its body at the named variable.
    ExE Name r r
  | Refl Tm0
  | -- | From @s = t@ and the motive at @s@, the motive at @t@.
    Subst Fm1 r r
  | PairInj1 r
  | PairInj2 r
  | -- | An atom equals neither a different atom nor a pair.
    Clash r
  | EqDec Tm0 Tm0
  | -- | Induction over trees: the motive for atoms, then for a pair given
    -- both halves.
    Induct Fm1 r r
  | -- | From a predicate's clauses at some arguments, the predicate.
    Fold Pred [Tm0] r
  | Unfold r
  | -- | Run closed code in a closed environment within a step budget.
    EvalRun Int Tree Tree
  | MarkovNil
  | -- | What was proved, with a name for the proof. The rule asks
    -- nothing; a checker of proofs can go through a named one once.
    Cited Name r
  deriving stock (Functor, Foldable, Traversable)

data Sequent = Sequent
  { hyps :: Set Fm0
  , concl :: Fm0
  }
  deriving stock (Eq, Show)

-- | Which rule was misapplied, and the formulas it objected to.
data Error = Error Text [Fm0]
  deriving stock (Show)

step :: Rule Sequent -> Either Error Sequent
step = stepWith defaultLogic

stepWith :: Logic -> Rule Sequent -> Either Error Sequent
stepWith logic = \case
  Assume p -> ok (Set.singleton p) p
  ImpI p (Sequent g q) -> ok (Set.delete p g) (Imp p q)
  ImpE (Sequent g pq) (Sequent d p) -> case pq of
    Imp p' q | p == p' -> ok (g <> d) q
    _ -> bad "ImpE" [pq, p]
  AndI (Sequent g p) (Sequent d q) -> ok (g <> d) (And p q)
  AndE1 (Sequent g pq) -> case pq of
    And p _ -> ok g p
    _ -> bad "AndE1" [pq]
  AndE2 (Sequent g pq) -> case pq of
    And _ q -> ok g q
    _ -> bad "AndE2" [pq]
  OrI1 (Sequent g p) q -> ok g (Or p q)
  OrI2 p (Sequent g q) -> ok g (Or p q)
  OrE (Sequent g pq) (Sequent d1 r1) (Sequent d2 r2) -> case pq of
    Or p q | r1 == r2 -> ok (g <> Set.delete p d1 <> Set.delete q d2) r1
    _ -> bad "OrE" [pq, r1, r2]
  BotE p (Sequent g q) -> case q of
    Bot -> ok g p
    _ -> bad "BotE" [q]
  AllI x (Sequent g p)
    | any (mentions x) g -> bad "AllI: variable free in a hypothesis" [p]
    | otherwise -> ok g (All (Hint x) (abstract x p))
  AllE t (Sequent g p) -> case p of
    All _ q -> ok g (instantiate t q)
    _ -> bad "AllE" [p]
  ExI hint q t (Sequent g p)
    | p == instantiate t q -> ok g (Ex hint q)
    | otherwise -> bad "ExI" [p, instantiate t q]
  ExE x (Sequent g e) (Sequent d r) -> case e of
    Ex _ q
      | mentions x q || mentions x r || any (mentions x) rest ->
          bad "ExE: variable not fresh" [e, r]
      | otherwise -> ok (g <> rest) r
      where
        rest = Set.delete (instantiate (free x) q) d
    _ -> bad "ExE" [e]
  Refl t -> ok mempty (Equal t t)
  Subst motive (Sequent g e) (Sequent d p) -> case e of
    Equal s t | p == instantiate s motive -> ok (g <> d) (instantiate t motive)
    _ -> bad "Subst" [e, p]
  PairInj1 (Sequent g e) -> case e of
    Equal (a :. _) (c :. _) -> ok g (Equal a c)
    _ -> bad "PairInj1" [e]
  PairInj2 (Sequent g e) -> case e of
    Equal (_ :. b) (_ :. d) -> ok g (Equal b d)
    _ -> bad "PairInj2" [e]
  Clash (Sequent g e) -> case e of
    Equal s t | clash s t -> ok g Bot
    _ -> bad "Clash" [e]
  EqDec s t -> ok mempty (Or (Equal s t) (Imp (Equal s t) Bot))
  Induct motive (Sequent g atomCase) (Sequent d pairCase)
    | atomCase /= forAtoms -> bad "Induct: atom case" [atomCase, forAtoms]
    | pairCase /= forPairs -> bad "Induct: pair case" [pairCase, forPairs]
    | otherwise -> ok (g <> d) (All "t" motive)
    where
      forAtoms = All "a" (Imp notPair motive)
      forPairs = All "x" (All "y" (Imp (at (bound I1)) (Imp (at (bound IZ)) (at (bound I1 :. bound IZ)))))
      at t = instantiateWith t motive
  Fold predicate args (Sequent g p)
    | length args /= arity predicate -> bad "Fold: wrong number of arguments" [p]
    | p == unfold predicate args -> ok g (Atomic predicate args)
    | otherwise -> bad "Fold" [p, unfold predicate args]
  Unfold (Sequent g p) -> case p of
    Atomic predicate args | length args == arity predicate -> ok g (unfold predicate args)
    _ -> bad "Unfold" [p]
  EvalRun budget env code -> case eval budget env code of
    Right (v, depth) -> ok mempty (Eval (numeral depth) (embed env) (embed code) (embed v))
    Left _ -> bad "EvalRun: no value within budget" []
  MarkovNil -> case logic of
    WithMarkov -> ok mempty markovNil
    Base -> bad "MarkovNil: disabled" []
  Cited _ s -> Right s
  where
    ok g p = Right (Sequent g p)
    bad rule ps = Left (Error rule ps)

clash :: Tm0 -> Tm0 -> Bool
clash (Symbol a) (Symbol b) = a /= b
clash (Atom _) (_ :. _) = True
clash (_ :. _) (Atom _) = True
clash _ _ = False

newtype Proof = Proof (Rule Proof)

check :: Proof -> Either Error Sequent
check = checkWith defaultLogic

checkWith :: Logic -> Proof -> Either Error Sequent
checkWith logic (Proof rule) = traverse (checkWith logic) rule >>= stepWith logic

data Thm = Thm !Logic Sequent Proof

instance HasField "requires" Thm Logic where
  getField (Thm logic _ _) = logic

instance HasField "hyps" Thm (Set Fm0) where
  getField (Thm _ s _) = s.hyps

instance HasField "concl" Thm Fm0 where
  getField (Thm _ s _) = s.concl

instance HasField "proof" Thm Proof where
  getField (Thm _ _ p) = p

by :: Rule Thm -> Either Error Thm
by = byWith defaultLogic

byWith :: Logic -> Rule Thm -> Either Error Thm
byWith logic rule = do
  s <- stepWith logic (fmap (\(Thm _ s _) -> s) rule)
  let needed = case rule of
        MarkovNil -> WithMarkov
        _ -> foldl' (\l thm -> max l thm.requires) Base rule
  when (needed > logic) (Left (Error "MarkovNil: disabled" []))
  -- The proofs of the premises are taken out of them now, or the proof
  -- would hold on to the premises themselves.
  let premises = fmap (.proof) rule
  pure (foldr seq (Thm needed s (Proof premises)) premises)
