{-# LANGUAGE StrictData #-}

-- | First-order formulas about trees.
--
-- Bound variables are well-scoped de Bruijn indices; free variables are
-- names. Formulas that differ only in binder hints are equal.
module Kernel.Formula
  ( Name
  , V (..)
  , Tm
  , Tm0
  , free
  , bound
  , Hint (..)
  , Fm (..)
  , Fm0
  , Fm1
  , subst
  , weaken
  , closed
  , instantiate
  , instantiateWith
  , abstract
  , freeVars
  , termFreeVars
  , notPair
  ) where

import Data.Set (Set)
import Data.Set qualified as Set
import Data.String (IsString)
import Data.Text (Text)
import DeBruijn (Ctx1, EmptyCtx, Idx, S, absurdIdx, unIdx, pattern I1, pattern I2, pattern IS, pattern IZ)

import Kernel.Tree

type Name = Text

data V ctx
  = Bound (Idx ctx)
  | Free Name
  deriving stock (Eq, Ord, Show)

type Tm ctx = T (V ctx)

type Tm0 = Tm EmptyCtx

free :: Name -> Tm ctx
free = Var . Free

bound :: Idx ctx -> Tm ctx
bound = Var . Bound

-- | A name to print a bound variable with. Carries no meaning.
newtype Hint = Hint Text
  deriving newtype (Show, IsString)

instance Eq Hint where
  _ == _ = True

instance Ord Hint where
  compare _ _ = EQ

data Fm ctx
  = Equal (Tm ctx) (Tm ctx)
  | -- | @Eval k env code value@: @code@ evaluates to @value@ in @env@,
    -- nesting applications at most @k@ deep.
    Eval (Tm ctx) (Tm ctx) (Tm ctx) (Tm ctx)
  | Bot
  | And (Fm ctx) (Fm ctx)
  | Or (Fm ctx) (Fm ctx)
  | Imp (Fm ctx) (Fm ctx)
  | All Hint (Fm (S ctx))
  | Ex Hint (Fm (S ctx))

deriving stock instance Eq (Fm ctx)

deriving stock instance Ord (Fm ctx)

deriving stock instance Show (Fm ctx)

type Fm0 = Fm EmptyCtx

type Fm1 = Fm Ctx1

-- | Simultaneous substitution for bound and free variables alike.
subst :: (V a -> Tm b) -> Fm a -> Fm b
subst s = \case
  Equal t u -> Equal (t >>= s) (u >>= s)
  Eval k r c v -> Eval (k >>= s) (r >>= s) (c >>= s) (v >>= s)
  Bot -> Bot
  And p q -> And (subst s p) (subst s q)
  Or p q -> Or (subst s p) (subst s q)
  Imp p q -> Imp (subst s p) (subst s q)
  All h p -> All h (subst (under s) p)
  Ex h p -> Ex h (subst (under s) p)

under :: (V a -> Tm b) -> V (S a) -> Tm (S b)
under s = \case
  Bound i -> unIdx (bound IZ) (weaken . s . Bound) i
  Free x -> weaken (s (Free x))

weaken :: Tm b -> Tm (S b)
weaken = fmap $ \case
  Bound i -> Bound (IS i)
  Free x -> Free x

closed :: Tm0 -> Tm ctx
closed = fmap $ \case
  Bound i -> absurdIdx i
  Free x -> Free x

instantiateWith :: Tm b -> Fm1 -> Fm b
instantiateWith t = subst $ \case
  Bound i -> unIdx t absurdIdx i
  Free x -> free x

instantiate :: Tm0 -> Fm1 -> Fm0
instantiate = instantiateWith

abstract :: Name -> Fm0 -> Fm1
abstract x = subst $ \case
  Bound i -> absurdIdx i
  Free y
    | y == x -> bound IZ
    | otherwise -> free y

freeVars :: Fm ctx -> Set Name
freeVars = \case
  Equal t u -> foldMap termFreeVars [t, u]
  Eval k r c v -> foldMap termFreeVars [k, r, c, v]
  Bot -> mempty
  And p q -> freeVars p <> freeVars q
  Or p q -> freeVars p <> freeVars q
  Imp p q -> freeVars p <> freeVars q
  All _ p -> freeVars p
  Ex _ p -> freeVars p

termFreeVars :: Tm ctx -> Set Name
termFreeVars = foldMap $ \case
  Free x -> Set.singleton x
  Bound _ -> mempty

-- | The bound variable is not a pair, which for a tree means it is an atom.
notPair :: Fm1
notPair = All "x" (All "y" (Imp (Equal (bound I2) (bound I1 :. bound IZ)) Bot))
