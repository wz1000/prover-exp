{-# LANGUAGE StrictData #-}

-- | The one datatype: binary trees with named leaves.
--
-- Fields are strict, so every tree is finite.
module Kernel.Tree
  ( T (..)
  , Tree
  , embed
  , pattern Nil
  , pattern Zero
  , pattern Succ
  , list
  , unlist
  , numeral
  , unNumeral
  ) where

import Control.Monad (ap)
import Data.String (IsString (..))
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (Void, absurd)

-- | Trees with variables drawn from @v@. Substitution is '>>='.
data T v
  = Atom !Text
  | T v :. T v
  | Var v
  deriving stock (Eq, Ord, Show, Functor, Foldable, Traversable)

infixr 5 :.

instance Applicative T where
  pure = Var
  (<*>) = ap

instance Monad T where
  Atom a >>= _ = Atom a
  (l :. r) >>= f = (l >>= f) :. (r >>= f)
  Var v >>= f = f v

instance IsString (T v) where
  fromString = Atom . Text.pack

-- | Closed trees: the values of the language, and its programs.
type Tree = T Void

embed :: Tree -> T v
embed = fmap absurd

pattern Nil :: T v
pattern Nil = Atom "Nil"

pattern Zero :: T v
pattern Zero = Atom "Z"

pattern Succ :: T v -> T v
pattern Succ n = Atom "S" :. n

list :: [T v] -> T v
list = foldr (:.) Nil

unlist :: T v -> Maybe [T v]
unlist = \case
  Nil -> Just []
  x :. xs -> (x :) <$> unlist xs
  _ -> Nothing

numeral :: Int -> T v
numeral n = iterate Succ Zero !! n

unNumeral :: T v -> Maybe Int
unNumeral = go 0
  where
    go !n = \case
      Zero -> Just n
      Succ k -> go (n + 1) k
      _ -> Nothing
