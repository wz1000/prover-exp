module Main where

import BeaverTable
import Control.Monad (forM_, unless)
import Data.Bits (testBit)
import Data.IntSet qualified as Tape
import Data.List (nub)
import Data.Map.Strict qualified as Map

check :: String -> Bool -> IO ()
check reason ok = unless ok (fail reason)

mirror :: Table -> Table
mirror = Map.map (\(q, bit, d) -> (q, bit, -d))

canonical :: Table -> Table
canonical m = Map.fromList [((rename q, b), (rename r, w, d))
                           | ((q, b), (r, w, d)) <- Map.toList m]
  where
    order = nub ([q | (q, _, _) <- take 573 (iterate (step m) blank)] ++ take 33 names)
    rename 'Z' = 'Z'
    rename q = Map.fromList (zip order names) Map.! q

-- Every read before the endpoint must lie in the given frame.
path :: Table -> (Int, Int) -> Config -> Config -> Int -> IO ()
path m (lo, hi) start goal = go start
  where
    go c 0 = check (show (start, c, goal)) (c == goal)
    go c@(q, x, _) k = do
      check ("escaped frame at " ++ show c) (q /= 'Z' && lo <= x && x <= hi)
      go (step m c) (k - 1)

-- Logical coordinates increase to the physical left.
frame :: Char -> Int -> String -> Config
frame q x bits = (q, x, Tape.fromList [i | (i, '1') <- zip [0 ..] bits])

core :: Table -> IO ()
core m = do
  let rules =
        [ ('G', "0K1O1O2G"), ('A', "3D3G3A1A"), ('M', "--1D3M1M")
        , ('D', "--0Y--1K"), ('K', "2V3K3M2K"), ('S', "0A--3M--")
        , ('V', "--0G0G2V"), ('Y', "3S3Y1A2Y"), ('c', "3S3c3Y2c")
        , ('Q', "3S3Q3c2Q"), ('O', "3S3O3Q2O") ]
      pairs (w : r : xs) = (w, r) : pairs xs
      pairs _ = []
      bits b = ["00", "01", "10", "11"] !! (fromEnum b - fromEnum '0')
      left q = q `elem` "GAMV"
      acts = [(q, b, w, r) | (q, s) <- rules, (b, (w, r)) <- zip "0123" (pairs s), r /= '-']
  check "internal rule count" (length acts == 38)
  forM_ acts $ \(q, b, w, r) -> do
    let start = frame q (fromEnum (left q)) (bits b)
        goal = frame r (if left r then -1 else 2) (bits w)
        exit [] = fail ("no block exit " ++ [q, b])
        exit (c@(_, x, _) : _) | x < 0 || x > 1 = check (show (q, b, c, goal)) (c == goal)
        exit ((s, _, _) : cs) = do
          check "early halt inside block" (s /= 'Z')
          exit cs
    exit (take 13 (iterate (step m) start))
  path m (0, 1) (frame 'V' 1 "00") (frame 'W' 0 "00") 1
  path m (0, 3) (frame 'I' 0 "1010") (frame 'K' 4 "0101") 10
  path m (0, 3) (frame 'K' 2 "0110") (frame 'K' 4 "0101") 8
  path m (0, 3) (frame 'K' 2 "0100") (frame 'G' (-1) "0010") 5

hooks :: Table -> [(Int, Int)] -> IO ()
hooks m visits = do
  let wall :: Char -> Int -> Int -> Config
      wall q x c = (q, x, Tape.fromList [-3 - i | i <- [0 .. 2], testBit c i])
  forM_ (zip visits (drop 1 visits)) $ \((a, steps), (b, _)) ->
    path m (-5, -1) (wall 'W' (-2) a) (wall 'I' 0 b) steps
  case reverse visits of
    (c, k) : _ -> path m (-5, -1) (wall 'W' (-2) c) (wall 'Z' (-4) 0) k
    [] -> fail "missing visits"

type Pass = ([Int], Int)

advance :: Pass -> Pass
advance ([], _) = error "empty program"
advance (v, h)
  | x == 0 = (body, h)
  | (next, _) : _ <- rest = (body ++ map snd kept, next)
  | otherwise = error "missing next width"
  where
    x = last v
    body = init v
    block = reverse (takeThroughParent (reverse body))
    takeThroughParent (a : as) = a : if a < x then [] else takeThroughParent as
    takeThroughParent [] = error "no parent"
    shift = case block of
      a : _ -> x - a - 1
      [] -> error "missing block"
    stream = [a + j * shift | j <- [1 ..], a <- block]
    (kept, rest) = span ((<= h) . fst)
      [(5 * i - a, a) | (i, a) <- zip [length body ..] stream]

-- Check the literal binary boundaries against the arithmetic update.
rounds :: Table -> Config -> Int -> Pass -> Int -> IO (Config, Pass, Int)
rounds m start counter seed = loop start seed 0
  where
    loop c program n 0 = pure (c, program, n)
    loop c program n k = do
      let (v, h) = advance program
          len = 5 * (length v - 1) - last v
          readCell p t = Tape.member p t
          word = concat [2 : replicate (4 + a - b) 3 | (a, b) <- zip v (drop 1 v)]
          blocks = word ++ 0 : replicate (h - len) 2
          markers = Tape.fromList [-3 - i | i <- [0 .. 2], testBit counter i]
          split j b = b == 2 && j == 1
          matches t = Tape.filter (< 0) t == markers && Tape.findMax t <= 2 * h + 1 &&
            and [let j = 2 * fromEnum (readCell i t) + fromEnum (readCell (i + 1) t)
                 in j == b || split j b | (i, b) <- zip [0,2 ..] blocks]
          walk i z@(q, x, t)
            | q == 'V' && not (readCell x t && readCell (x - 1) t) =
                let d@(r, y, u) = step m (step m z) in do
                  check ("round boundary " ++ show k)
                    (r == 'G' && y == 2 * len - 1 && length word == len && matches u)
                  loop d (v, h) (i + 2) (k - 1)
            | i > 20000000 || q == 'Z' || x < -2 = fail "round escaped"
            | otherwise = walk (i + 1) (step m z)
      walk n c

main :: IO ()
main = do
  refs <- tables "references.tsv"
  orig <- maybe (fail "missing reference") pure (lookup 33 refs)
  let changes =
        [ (('C', False), ('I', True, -1)), (('L', False), ('f', False, -1))
        , (('f', False), ('g', False, 1)), (('f', True), ('I', False, -1))
        , (('g', False), ('C', True, -1)), (('h', False), ('X', True, -1)) ]
      raw = Map.union (Map.fromList changes) orig
      old = mirror orig
      new = mirror raw
      at origin m = iterate (step m) ('A', origin, Tape.empty)
  file <- readFile "seven-33.txt"
  check "published table" (parse 33 (takeWhile (/= '\n') file) == canonical raw)
  mapM_ core [old, new]
  hooks old [(0,4),(1,6),(2,4),(3,8),(6,4),(7,4)]
  hooks new [(0,8),(3,6),(2,10),(5,6),(4,8),(7,6),(6,4)]
  let a = at 2 old
      b = at 1 new
  check "old boot" (a !! 53 == frame 'G' 1 "1000101010")
  check "new boot" (b !! 46 == frame 'G' 1 "10001010")
  check "pass one exit" (b !! 477 == frame 'W' (-2) (concat (replicate 11 "10")))
  check "second pass" (b !! 572 == ('G', 19, Tape.fromList ([-4,-3,22] ++ [1,3 .. 19])))
  (_, (u, h), n) <- rounds old (a !! 53) 0 ([0,4], 4) 400
  check "old 400" ((length u, h, n + 53) == (71, 445, 1641261))
  let (w, z) = iterate advance (u, h) !! 19600
  check "old 20000" ((length w, z) == (456, 2370))
  (_, (v, t), j) <- rounds new (b !! 572) 3 ([0,4 .. 40], 11) 400
  check (show (length v, t, take 14 v, j + 572)) ((length v, t, take 11 v, j + 572) == (251, 1213, [0,4 .. 36] ++ [35], 383176))
  putStrLn ("Both cores, counters and checkpoints passed. New checkpoint at " ++ show (572 + j))
