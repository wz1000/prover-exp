module Replay (replay, haltTime) where

import Data.Array (Array, listArray, (!))
import Data.IntSet qualified as Set

import Binary

data Outcome a b = Limit a | Halt Int | Result b

-- Observations use the slot before the transition and its one-based time.
run :: Int -> Machine -> a -> (Int -> Slot -> a -> Either b a) -> Outcome a b
run limit m initial observe = go 0 0 0 Set.empty initial
  where
    rows :: Array Int (Edge, Edge)
    rows = listArray (0, length m.table - 1) m.table

    go !n !q !x !tape !acc
      | q == -1 = Halt n
      | n >= limit = Limit acc
      | otherwise =
          let b = Set.member x tape
              (write, dir, next) = (if b then snd else fst) (rows ! q)
              tape' = if write == b then tape else (if write then Set.insert else Set.delete) x tape
              x' = if dir == R then x + 1 else x - 1
           in case observe (n + 1) (q, b) acc of
                Left result -> Result result
                Right acc' -> go (n + 1) next x' tape' acc'

haltTime :: Int -> Machine -> Either String Int
haltTime limit m = case m.output of
  Booping{} -> Left "Expected a halting table"
  Halting _ -> case run limit m () (\_ _ -> Right) of
    Halt n -> Right n
    _ -> Left "Step limit"

-- Each pair is (closing step, beep count).
replay :: Int -> Int -> Machine -> Either String [(Int, Int)]
replay limit count m = case m.output of
  Halting{} -> Left "Expected a booping table"
  Booping beep boop
    | count <= 0 -> Right []
    | otherwise -> case run limit m (Nothing, count, []) (observe beep boop) of
        Limit (_, remaining, _) -> Left ("Step limit after " <> show (count - remaining) <> " intervals")
        Halt _ -> Left "Unexpected halt"
        Result xs -> Right xs
  where
    observe beep boop n slot acc@(interval, !remaining, xs)
      | slot == boop = case interval of
          Nothing -> Right (Just 0, remaining, xs)
          Just k | remaining == 1 -> Left (reverse ((n, k) : xs))
                 | otherwise -> Right (Just 0, remaining - 1, (n, k) : xs)
      | slot == beep, Just !k <- interval = Right (Just (k + 1), remaining, xs)
      | otherwise = Right acc
