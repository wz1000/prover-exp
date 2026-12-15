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
  , Body (..)
  , Bundle (..)
  , share
  , checkBundleWith
  , checkEntriesWith
  , check
  , checkWith
  , Thm
  , by
  , byWith
  ) where

import Control.Monad (when)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import DeBruijn (pattern I1, pattern IZ)
import GHC.Records (HasField (..))
import Numeric.Natural (Natural)

import Kernel.Definition (arity, unfold)
import Kernel.Eval (eval)
import Kernel.Formula
import Kernel.Proof
import Kernel.Tree

data Logic = Base | WithMarkov
  deriving stock (Eq, Ord, Show)

defaultLogic :: Logic
defaultLogic = WithMarkov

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

check :: Proof -> Either Error Sequent
check = checkWith defaultLogic

checkWith :: Logic -> Proof -> Either Error Sequent
checkWith logic = checkBundleWith logic . share

type Table = Map Natural (Either Error Sequent)

-- | As in checkAll, each entry sees only earlier verdicts. A refusal
-- affects the root only through a citation, and later entries shadow.
checkEntriesWith :: Logic -> [(Natural, Body)] -> Table
checkEntriesWith logic = foldl' add mempty
  where
    add table (key, body) = Map.insert key (given logic table body) table

given :: Logic -> Table -> Body -> Either Error Sequent
given _ table (Cite key) = Map.findWithDefault (Left (Error "Cite" [])) key table
given logic table (Apply rule) = traverse (given logic table) rule >>= stepWith logic

checkBundleWith :: Logic -> Bundle -> Either Error Sequent
checkBundleWith logic (Bundle entries root) =
  let !table = checkEntriesWith logic entries
   in given logic table root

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
