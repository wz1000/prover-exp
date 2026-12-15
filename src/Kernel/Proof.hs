{-# LANGUAGE MagicHash #-}

module Kernel.Proof
  ( Rule (..)
  , Proof (..)
  , Body (..)
  , Bundle (..)
  , share
  ) where

import Control.Monad.Trans.State.Strict (State, get, put, runState)
import Data.List (find)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as Text
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)

import Kernel.Formula
import Kernel.Tree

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
  deriving stock (Eq, Functor, Foldable, Traversable)

-- | A proof built from its premises. Names are sharing hints.
newtype Proof = Proof (Rule Proof)

-- | A proof relative to the preceding entries of a bundle.
data Body = Apply (Rule Body) | Cite Name
  deriving stock (Eq)

data Bundle = Bundle [(Name, Body)] Body

data Entry = Entry Proof Name Body
data Book = Book !(Map Name [Entry]) !(Set Name) [(Name, Body)]

-- | Equal labels need not represent equal proofs. Compare bodies only
-- after resolving their references. A shared pointer saves this descent.
share :: Proof -> Bundle
share p = case runState (visit p) (Book mempty mempty []) of
  (root, Book _ _ rev) -> Bundle (reverse rev) root
  where
    visit :: Proof -> State Book Body
    visit (Proof (Cited name sub)) = do
      Book seen _ _ <- get
      case find (identical sub) (Map.findWithDefault [] name seen) of
        Just (Entry _ key _) -> pure (Cite key)
        Nothing -> do
          body <- visit sub
          Book known used entries <- get
          let earlier = Map.findWithDefault [] name known
          case find (\(Entry _ _ b) -> body == b) earlier of
            Just (Entry _ key _) -> pure (Cite key)
            Nothing -> do
              let key = available used name
                  index = Map.insert name (Entry sub key body : earlier) known
              put (Book index (Set.insert key used) ((key, body) : entries))
              pure (Cite key)
    visit (Proof rule) = Apply <$> traverse visit rule

    identical !a (Entry !b _ _) = isTrue# (reallyUnsafePtrEquality# a b)

    available used name
      | Set.notMember name used = name
      | otherwise = next (Set.size used)
      where
        next n
          | Set.member key used = next (n + 1)
          | otherwise = key
          where
            key = name <> "#" <> Text.pack (show n)
