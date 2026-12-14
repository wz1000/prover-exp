module Replay (replay) where

import Data.Array (Array, listArray, (!))
import Data.IntSet qualified as Set

import Binary

-- Replay the table alone from blank. Each pair is (closing step, beep count).
replay :: Int -> Int -> Machine -> Either String [(Int, Int)]
replay limit count m = go 0 0 0 Set.empty Nothing count []
  where
    rows :: Array Int (Edge, Edge)
    rows = listArray (0, length m.table - 1) m.table

    go !n !q !x !tape !interval !remaining acc
      | remaining == 0 = Right (reverse acc)
      | n >= limit = Left ("Step limit after " <> show (count - remaining) <> " intervals")
      | otherwise =
          let b = Set.member x tape
              (write, dir, next) = (if b then snd else fst) (rows ! q)
              tape' = if write == b then tape else (if write then Set.insert else Set.delete) x tape
              x' = if dir == R then x + 1 else x - 1
              advance = go (n + 1) next x' tape'
           in case interval of
                Just !k
                  | (q, b) == m.boop -> advance (Just 0) (remaining - 1) ((n + 1, k) : acc)
                  | (q, b) == m.beep -> advance (Just (k + 1)) remaining acc
                _ -> advance (if (q, b) == m.boop then Just 0 else interval) remaining acc
