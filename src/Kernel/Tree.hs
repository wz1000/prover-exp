{-# LANGUAGE MagicHash #-}

-- | The one datatype: binary trees with named leaves.
module Kernel.Tree
  ( T (Atom, Symbol, (:.), Var)
  , Tree
  , embed
  , bare
  , pattern Nil
  , pattern Zero
  , pattern Succ
  , list
  , bareList
  , unlist
  , numeral
  , unNumeral
  ) where

import Control.Monad (ap)
import Data.String (IsString (..))
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (Void, absurd)
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)
import Kernel.Atom qualified as A

-- | Trees with variables drawn from @v@. Substitution is '>>='.
--
-- A closed pair can be held 'Whole' so substitution can skip it.
-- Leaves are already closed.
data T v
  = Symbol !A.Atom
  | Fork (T v) (T v)
  | Variable v
  | -- | The payload is always a 'Fork'.
    Whole !Tree
  deriving stock (Functor, Foldable, Traversable)

pattern Atom :: Text -> T v
pattern Atom a <- Symbol (A.toText -> a)
  where
    Atom a = Symbol (A.fromText a)

pattern (:.) :: T v -> T v -> T v
pattern l :. r <- (halves -> Just (l, r))
  where
    l :. r = case (knownClosed l, knownClosed r) of
      (Just a, Just b) -> Whole (Fork a b)
      _ -> Fork l r

pattern Var :: v -> T v
pattern Var v = Variable v

{-# COMPLETE Atom, (:.), Var #-}
{-# COMPLETE Symbol, (:.), Var #-}

infixr 5 :.

halves :: T v -> Maybe (T v, T v)
halves = \case
  Fork l r -> Just (l, r)
  Whole (Fork l r) -> Just (embed l, embed r)
  _ -> Nothing
{-# INLINE halves #-}

-- | Recognise closed subtrees without descending into a 'Fork'.
knownClosed :: T v -> Maybe Tree
knownClosed = \case
  Symbol a -> Just (Symbol a)
  Whole t -> Just t
  _ -> Nothing

-- | Whether two trees are one and the same in memory, as the parts of a
-- tree that was never copied are. It saves comparing them; trees that
-- are not may be equal all the same.
identical :: T v -> T v -> Bool
identical s t = isTrue# (reallyUnsafePtrEquality# s t)
{-# INLINE identical #-}

instance Eq v => Eq (T v) where
  s == t =
    identical s t || case (s, t) of
      (Symbol a, Symbol b) -> a == b
      (Fork a b, Fork c d) -> a == c && b == d
      (Variable a, Variable b) -> a == b
      (Whole a, Whole b) -> a == b
      (Whole (Fork a b), Fork c d) -> embed a == c && embed b == d
      (Fork a b, Whole (Fork c d)) -> a == embed c && b == embed d
      _ -> False

-- | Atoms, then pairs, then variables.
instance Ord v => Ord (T v) where
  compare s t
    | identical s t = EQ
    | otherwise = case (s, t) of
        (Symbol a, Symbol b) -> compare a b
        (Symbol _, _) -> LT
        (_, Symbol _) -> GT
        (Variable a, Variable b) -> compare a b
        (Variable _, _) -> GT
        (_, Variable _) -> LT
        (Whole a, Whole b) -> compare a b
        (Fork a b, Fork c d) -> compare a c <> compare b d
        (Whole (Fork a b), Fork c d) -> compare (embed a) c <> compare (embed b) d
        (Fork a b, Whole (Fork c d)) -> compare a (embed c) <> compare b (embed d)
        _ -> EQ

instance Show v => Show (T v) where
  showsPrec d = \case
    Atom a -> showParen (d > 10) (showString "Atom " . showsPrec 11 a)
    l :. r -> showParen (d > 5) (showsPrec 6 l . showString " :. " . showsPrec 5 r)
    Var v -> showParen (d > 10) (showString "Var " . showsPrec 11 v)

instance Applicative T where
  pure = Var
  (<*>) = ap

instance Monad T where
  Symbol a >>= _ = Symbol a
  Fork l r >>= f = (l >>= f) :. (r >>= f)
  Variable v >>= f = f v
  Whole t >>= _ = Whole t

instance IsString (T v) where
  fromString = Atom . Text.pack

-- | Closed trees: the values of the language, and its programs.
type Tree = T Void

embed :: Tree -> T v
embed = \case
  Symbol a -> Symbol a
  t@(Fork _ _) -> Whole t
  Variable v -> absurd v
  Whole t -> Whole t

-- | The same closed tree, not held whole: for taking apart, as its halves
-- then come as they are.
bare :: Tree -> Tree
bare = \case
  Whole t -> t
  t -> t

pattern Nil :: T v
pattern Nil = Symbol A.Nil

pattern Zero :: T v
pattern Zero = Symbol A.Z

pattern Succ :: T v -> T v
pattern Succ n = Symbol A.S :. n

list :: [T v] -> T v
list = foldr (:.) Nil

-- Build a closed list without inspecting its elements or its tail.
bareList :: [Tree] -> Tree
bareList = foldr Fork Nil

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
