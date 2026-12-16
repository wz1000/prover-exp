module Packing (address, separate, pack, packFrom) where

import Binary
import Data.List (nub, sort)
import Data.Map.Strict qualified as Map

type Arm q = Maybe (Bit, Move, q)
type Row q = (Arm q, Arm q)

address :: Ord q => q -> [[q]] -> q -> Int
address halt groups = (indices Map.!)
  where
    indices = Map.fromList ((halt,-1) : [(p,i) | (i,group) <- zip [0..] groups, p <- group])

-- A disagreement after a common sequence of reads forbids a merger.
separate :: Eq q => q -> (q -> Row q) -> q -> q -> Bool
separate halt row = go []
  where
    go seen p q
      | p == q || (p, q) `elem` seen = False
      | p == halt || q == halt = True
      | otherwise = any conflict [fst, snd]
      where
        conflict get = case (get (row p), get (row q)) of
          (Just (a, d, x), Just (b, e, y)) ->
            a /= b || d /= e || go ((p, q) : seen) x y
          _ -> False

pack :: (Ord q, Enum q, Bounded q) => q -> (q -> Row q) -> [[q]] -> (q, Bit) -> Machine
pack = packFrom minBound

packFrom :: (Ord q, Enum q, Bounded q) => q -> q -> (q -> Row q) -> [[q]] -> (q, Bit) -> Machine
packFrom first halt row groups (stop, bit)
  | sort (halt : concat groups) /= [first .. maxBound] = error "invalid phase partition"
  | otherwise = Machine (map build groups) (Halting (index stop, bit))
  where
    index = address halt groups
    build group = (choose (map fst rows), choose (map snd rows))
      where rows = map row group
    choose arms = case nub [(b, d, index q) | Just (b, d, q) <- arms] of
      [edge] -> edge
      [] -> error "unused arm"
      _ -> error "incompatible phases"
