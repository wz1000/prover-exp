module BeaverTable (Slot, Table, Config, names, move, parse, render, blank, slot, step, tables) where

import Data.IntSet qualified as Tape
import Data.List (intercalate)
import Data.Map.Strict qualified as Map

type Slot = (Char, Bool)
type Move = (Char, Bool, Int)
type Table = Map.Map Slot Move
type Config = (Char, Int, Tape.IntSet)

names :: String
names = ['A' .. 'Y'] ++ ['a' .. 'z']

parse :: Int -> String -> Table
parse n s
  | n > 0 && n <= length names && render t == s
  , length [() | ('Z', _, _) <- Map.elems t] == 1
  , all (\(q, _, _) -> q == 'Z' || q `elem` states) (Map.elems t) = t
  | otherwise = error ("invalid table for " ++ show n)
  where
    states = take n names
    slots = [(q, b) | q <- states, b <- [False, True]]
    t = Map.fromList (zip slots (decode (filter (/= '_') s)))
    decode (b : d : q : rest) = (q, b == '1', if d == 'L' then -1 else 1) : decode rest
    decode _ = []

move :: Move -> String
move (q, b, d) = [if b then '1' else '0', if d < 0 then 'L' else 'R', q]

render :: Table -> String
render t = intercalate "_" [move (t Map.! (q, False)) ++ move (t Map.! (q, True))
                           | q <- take (Map.size t `div` 2) names]

blank :: Config
blank = ('A', 0, Tape.empty)

slot :: Config -> Slot
slot (q, i, t) = (q, Tape.member i t)

step :: Table -> Config -> Config
step m c@(_, i, t) = (q, i + d, (if b then Tape.insert else Tape.delete) i t)
  where (q, b, d) = m Map.! slot c

tables :: FilePath -> IO [(Int, Table)]
tables file = map row . filter (not . null) . map (takeWhile (/= '#')) . lines <$> readFile file
  where
    row line = case words line of
      [n, s] -> (read n, parse (read n) s)
      _ -> error "expected state count and table"
