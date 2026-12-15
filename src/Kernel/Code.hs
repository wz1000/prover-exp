-- | The shapes of trees that "Kernel.Definition" gives meaning to:
-- programs, closures and types.
module Kernel.Code
  ( -- * Programs
    --
    -- | Variables are de Bruijn indices into the environment, a
    -- right-nested list of values. A 'CLam' names the code that builds the
    -- environment its body will run in, so a closure 'Clo' holds exactly
    -- what it captured.
    pattern CVar
  , pattern CQuote
  , pattern CPair
  , pattern CLam
  , pattern CApp
  , pattern CLet
  , pattern CSplit
  , pattern CEq
  , pattern Clo

    -- * Types
    --
    -- | A family of types is a function from members to types.
  , pattern TNat
  , pattern TTree
  , pattern TPi
  , pattern TIsect
  , pattern TSigma
  , pattern TSet
  , pattern TId
  , pattern TUniverse
  , pattern TRefl
  ) where

import Kernel.Atom qualified as A
import Kernel.Tree

pattern CVar :: T v -> T v
pattern CVar n = Symbol A.Var :. n :. Nil

pattern CQuote :: T v -> T v
pattern CQuote v = Symbol A.Quote :. v :. Nil

pattern CPair :: T v -> T v -> T v
pattern CPair a b = Symbol A.Pair :. a :. b :. Nil

pattern CLam :: T v -> T v -> T v
pattern CLam captured body = Symbol A.Lam :. captured :. body :. Nil

pattern CApp :: T v -> T v -> T v
pattern CApp f a = Symbol A.App :. f :. a :. Nil

pattern CLet :: T v -> T v -> T v
pattern CLet a b = Symbol A.Let :. a :. b :. Nil

-- | Binds the two halves of a pair in the first branch.
pattern CSplit :: T v -> T v -> T v -> T v
pattern CSplit scrutinee onPair onAtom = Symbol A.Split :. scrutinee :. onPair :. onAtom :. Nil

pattern CEq :: T v -> T v -> T v -> T v -> T v
pattern CEq a b same different = Symbol A.Eq :. a :. b :. same :. different :. Nil

pattern Clo :: T v -> T v -> T v
pattern Clo captured body = Symbol A.Clo :. captured :. body :. Nil

-- | The numerals.
pattern TNat :: T v
pattern TNat = Symbol A.Nat

-- | All trees, equal only when identical.
pattern TTree :: T v
pattern TTree = Symbol A.Tree

-- | Functions taking equal members of the domain to equal members of the
-- family there.
pattern TPi :: T v -> T v -> T v
pattern TPi domain family = Symbol A.Pi :. domain :. family :. Nil

-- | What belongs to every type of the family at once.
pattern TIsect :: T v -> T v -> T v
pattern TIsect domain family = Symbol A.Isect :. domain :. family :. Nil

pattern TSigma :: T v -> T v -> T v
pattern TSigma domain family = Symbol A.Sigma :. domain :. family :. Nil

-- | The members of the type at which the family is inhabited.
pattern TSet :: T v -> T v -> T v
pattern TSet domain family = Symbol A.Set :. domain :. family :. Nil

-- | Inhabited, by 'TRefl', when the two are equal members of the type.
-- A type whatever the two are, so that it can say of any tree that it
-- is a member.
pattern TId :: T v -> T v -> T v -> T v
pattern TId ty a b = Symbol A.Id :. ty :. a :. b :. Nil

-- | The types of a lower level.
pattern TUniverse :: T v -> T v
pattern TUniverse level = Symbol A.U :. level :. Nil

pattern TRefl :: T v
pattern TRefl = Symbol A.Refl
