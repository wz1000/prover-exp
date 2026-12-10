-- | The shapes of trees that evaluation treats as programs and closures.
--
-- Variables are de Bruijn indices into the environment, a right-nested
-- list of values. A 'CLam' names the code that builds the environment its
-- body will run in, so a closure 'Clo' holds exactly what it captured.
module Kernel.Code
  ( pattern CVar
  , pattern CQuote
  , pattern CPair
  , pattern CLam
  , pattern CApp
  , pattern CLet
  , pattern CSplit
  , pattern CEq
  , pattern Clo
  ) where

import Kernel.Tree

pattern CVar :: T v -> T v
pattern CVar n = Atom "Var" :. n :. Nil

pattern CQuote :: T v -> T v
pattern CQuote v = Atom "Quote" :. v :. Nil

pattern CPair :: T v -> T v -> T v
pattern CPair a b = Atom "Pair" :. a :. b :. Nil

pattern CLam :: T v -> T v -> T v
pattern CLam captured body = Atom "Lam" :. captured :. body :. Nil

pattern CApp :: T v -> T v -> T v
pattern CApp f a = Atom "App" :. f :. a :. Nil

pattern CLet :: T v -> T v -> T v
pattern CLet a b = Atom "Let" :. a :. b :. Nil

-- | Binds the two halves of a pair in the first branch.
pattern CSplit :: T v -> T v -> T v -> T v
pattern CSplit scrutinee onPair onAtom = Atom "Split" :. scrutinee :. onPair :. onAtom :. Nil

pattern CEq :: T v -> T v -> T v -> T v -> T v
pattern CEq a b same different = Atom "Eq" :. a :. b :. same :. different :. Nil

pattern Clo :: T v -> T v -> T v
pattern Clo captured body = Atom "Clo" :. captured :. body :. Nil
