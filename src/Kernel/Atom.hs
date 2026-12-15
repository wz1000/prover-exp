-- | Frequently inspected atoms have nullary constructors. Their spelling
-- still determines the order of atoms in sequents.
module Kernel.Atom
  ( Atom (Nil, Z, S, Var, Quote, Pair, Lam, App, Let, Split, Eq, Clo, True, False, Nat, Tree, Pi, Isect, Sigma, Set, Id, U, Refl)
  , fromText
  , toText
  , toNatural
  , fromNatural
  ) where

import Data.Char (chr, ord)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Numeric.Natural (Natural)
import Prelude hiding (False, True)

data Atom
  = Nil | Z | S | Var | Quote | Pair | Lam | App | Let | Split | Eq | Clo
  | True | False | Nat | Tree | Pi | Isect | Sigma | Set | Id | U | Refl
  | Other !Text
  deriving stock (Eq)

instance Ord Atom where
  compare x y
    | x == y = EQ
    | otherwise = compare (toText x) (toText y)

toText :: Atom -> Text
toText = \case
  Nil -> "Nil"
  Z -> "Z"
  S -> "S"
  Var -> "Var"
  Quote -> "Quote"
  Pair -> "Pair"
  Lam -> "Lam"
  App -> "App"
  Let -> "Let"
  Split -> "Split"
  Eq -> "Eq"
  Clo -> "Clo"
  True -> "True"
  False -> "False"
  Nat -> "Nat"
  Tree -> "Tree"
  Pi -> "Pi"
  Isect -> "Isect"
  Sigma -> "Sigma"
  Set -> "Set"
  Id -> "Id"
  U -> "U"
  Refl -> "Refl"
  Other name -> name

fromText :: Text -> Atom
fromText name = Map.findWithDefault (Other name) name symbols

symbols :: Map.Map Text Atom
symbols = Map.fromList [(toText a, a) | a <- reserved]

-- The first fourteen agree with the alphabet of Shared.Difference.Omega.PX.Codes.
reserved :: [Atom]
reserved =
  [ Nil, Z, S, Var, Quote, Pair, Lam, App, Let, Split, Eq, Clo, True, False
  , Nat, Tree, Pi, Isect, Sigma, Set, Id, U, Refl
  ]

-- Swap the first codes with the ranks of the reserved spellings. The
-- displaced names (empty or a single control character) remain distinct.
exchange :: Natural -> Natural
exchange n = Map.findWithDefault n n swaps
  where
    swaps = Map.fromList [(k, v) | (i, a) <- zip [0 ..] reserved, let j = rank (toText a), (k, v) <- [(i, j), (j, i)]]

toNatural :: Atom -> Natural
toNatural = exchange . rank . toText

fromNatural :: Natural -> Atom
fromNatural = fromText . Text.unfoldr digit . exchange
  where
    digit 0 = Nothing
    digit n =
      let (rest, d) = (n - 1) `quotRem` radix
          i = fromIntegral d
       in Just (chr (if i < 0xd800 then i else i + 0x800), rest)

-- Bijective base over Unicode scalar values, least significant first.
radix :: Natural
radix = 0x110000 - 0x800

rank :: Text -> Natural
rank = Text.foldr add 0
  where
    add c n =
      let i = ord c
       in 1 + fromIntegral (if i < 0xd800 then i else i - 0x800) + radix * n
