-- | The one datatype: binary trees with named leaves.
module Kernel.Tree
  ( T (Atom, (:.), Var)
  , Tree
  , embed
  , bare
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
--
-- A tree without variables can be held 'Whole'. It is the same tree
-- either way, but what only concerns variables does not go into one held
-- whole, however large it is; and a pair of two such is made whole.
data T v
  = Leaf !Text
  | Fork (T v) (T v)
  | Variable v
  | -- | Of a 'Fork', always.
    Whole !Tree
  deriving stock (Functor, Foldable, Traversable)

pattern Atom :: Text -> T v
pattern Atom a = Leaf a

pattern (:.) :: T v -> T v -> T v
pattern l :. r <- (halves -> Just (l, r))
  where
    l :. r = case (whole l, whole r) of
      (Just a, Just b) -> Whole (Fork a b)
      _ -> Fork l r

pattern Var :: v -> T v
pattern Var v = Variable v

{-# COMPLETE Atom, (:.), Var #-}

infixr 5 :.

halves :: T v -> Maybe (T v, T v)
halves = \case
  Fork l r -> Just (l, r)
  Whole (Fork l r) -> Just (embed l, embed r)
  _ -> Nothing
{-# INLINE halves #-}

-- | A tree seen to have no variables, short of looking through it.
whole :: T v -> Maybe Tree
whole = \case
  Leaf a -> Just (Leaf a)
  Whole t -> Just t
  _ -> Nothing

instance Eq v => Eq (T v) where
  Leaf a == Leaf b = a == b
  Fork a b == Fork c d = a == c && b == d
  Variable a == Variable b = a == b
  Whole a == Whole b = a == b
  Whole (Fork a b) == Fork c d = embed a == c && embed b == d
  Fork a b == Whole (Fork c d) = a == embed c && b == embed d
  _ == _ = False

-- | Atoms, then pairs, then variables.
instance Ord v => Ord (T v) where
  compare (Leaf a) (Leaf b) = compare a b
  compare (Leaf _) _ = LT
  compare _ (Leaf _) = GT
  compare (Variable a) (Variable b) = compare a b
  compare (Variable _) _ = GT
  compare _ (Variable _) = LT
  compare (Whole a) (Whole b) = compare a b
  compare (Fork a b) (Fork c d) = compare a c <> compare b d
  compare (Whole (Fork a b)) (Fork c d) = compare (embed a) c <> compare (embed b) d
  compare (Fork a b) (Whole (Fork c d)) = compare a (embed c) <> compare b (embed d)
  compare _ _ = EQ

instance Show v => Show (T v) where
  showsPrec d = \case
    Atom a -> showParen (d > 10) (showString "Atom " . showsPrec 11 a)
    l :. r -> showParen (d > 5) (showsPrec 6 l . showString " :. " . showsPrec 5 r)
    Var v -> showParen (d > 10) (showString "Var " . showsPrec 11 v)

instance Applicative T where
  pure = Var
  (<*>) = ap

instance Monad T where
  Leaf a >>= _ = Leaf a
  Fork l r >>= f = (l >>= f) :. (r >>= f)
  Variable v >>= f = f v
  Whole t >>= _ = Whole t

instance IsString (T v) where
  fromString = Atom . Text.pack

-- | Closed trees: the values of the language, and its programs.
type Tree = T Void

embed :: Tree -> T v
embed = \case
  Leaf a -> Leaf a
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
