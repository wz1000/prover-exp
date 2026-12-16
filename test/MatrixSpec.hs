module MatrixSpec (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (ST, runST)
import Data.Array (Array, bounds, listArray, (!))
import Data.Array.ST (STUArray, getAssocs, newArray, readArray, writeArray)
import Data.IntMap.Strict qualified as IntMap
import Data.IntSet qualified as Set
import Data.List (intercalate, tails)
import Data.Map.Strict qualified as Map
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))

import Binary
import Kernel.Tree
import Matrix qualified
import Recheck (answer)
import Script.Load (Loaded (..), load)
import Script.Run (Context (..))

-- Newest slot first. The three oldest fields are padding.
seed :: Int -> [Int]
seed h = replicate h (2*h + 5) ++ replicate (2*h + 3) 3

cut :: Int -> [Int] -> [Int]
cut _ [] = []
cut _ (3 : vs) = vs
cut h (w : vs) = zipWith copy [d-2,d-3..0] (drop 1 vs) ++ vs
  where
    d = w - 5
    copy t v = if v >= 5+h+t then v+d else v

-- Reconstruct each entry by following its parent to a previously decoded column.
matrix :: Int -> [Int] -> [[Int]]
matrix h = decode . drop 3 . reverse
  where
    k = 2*h
    decode = go []
    go cols [] = reverse cols
    go cols fields =
      let (block, rest) = splitAt k fields
          depth _ 3 = 0
          depth r v = 1 + (cols !! ((v - 5) `div` k - 1)) !! r
          col = zipWith depth [0..] (take h (block ++ repeat 3))
       in go (col : cols) rest

asTree :: [[Int]] -> Tree
asTree cols = list (map (list . map numeral . take height) (reverse cols))
  where
    height = maximum (0 : [j | col <- cols, (j, v) <- zip [1..] col, v > 0])

checkSlots :: Assertion
checkSlots = do
  checked <- load (fmap Just . Text.readFile) 10000000 "theories/Shared/Ordinals/matrices.px"
  driver <- either (assertFailure . Text.unpack) pure checked
  let raw xs i = answer 600000000 (driver.context.globals Map.! "matrixCut") (asTree xs :. numeral i)
  forM_ [2,4,6,8] $ \h -> do
    let k = 2*h
        path = takeWhile (not . null) (iterate (cut h) (seed h))
        small = takeWhile ((<= 16*k + 3) . length . snd) (zip [0 :: Int ..] path)
        larger = [(97, path !! 97) | h == 8]
    asTree (matrix h (seed h)) @?= list [list (replicate h (numeral 1)), list (replicate h Zero)]
    forM_ (small ++ larger) $ \(n, fields) -> case fields of
      w : _ | w /= 3 -> do
        let before = matrix h fields
            after = matrix h (cut h fields)
            width = length before - 1 + (w - 5) `div` k
            prefix = take width after
        case raw before 1 of
          Left e -> assertFailure (show (h, n, e))
          Right result -> assertBool (show (h, n)) (result == list [asTree prefix])
      _ -> pure ()

type Tape = (Int, Int, Set.IntSet)

tape :: Int -> [Int] -> Int -> Int -> Int -> Tape
tape q fields gap w p = (q, 0, Set.fromList [i | (i, True) <- zip [0..] bits])
  where
    ones n = replicate n True
    bits = intercalate [False] (map ones fields) ++ replicate gap False
        ++ ones w ++ [False] ++ ones p

edges :: IntMap.IntMap (Edge, Edge)
edges = IntMap.fromList (zip [0..] Matrix.machine.table)

walk :: Int -> Int -> Tape -> (Int, Tape)
walk limit goal = go 0
  where
    go !n (q, x, cells)
      | q < 0 || n == limit || (n > 0 && q == goal && not (Set.null cells) && Set.findMin cells == x) =
          (n, (q, 0, Set.mapMonotonic (subtract x) cells))
      | otherwise =
          let (b, d, j) = (if Set.member x cells then snd else fst) (edges IntMap.! q)
              edited = (if b then Set.insert else Set.delete) x cells
           in go (n+1) (j, if d == R then x-1 else x+1, edited)

register :: Int -> Int -> Tape
register = tape Matrix.startPass [] 0

board :: Int -> Int -> Tape
board w = tape Matrix.enter (replicate (w `div` 2 - 2) (w+1)) (4*w-3) w

-- A disagreement after a common sequence of reads forbids a merger.
separate :: [(Matrix.Q, Matrix.Q)] -> Matrix.Q -> Matrix.Q -> Bool
separate seen p q
  | p == q || (p, q) `elem` seen = False
  | p == Matrix.Halt || q == Matrix.Halt = True
  | otherwise = any conflict [fst, snd]
  where
    conflict get = case (get (Matrix.row p), get (Matrix.row q)) of
      (Just (a, d, x), Just (b, e, y)) ->
        a /= b || d /= e || separate ((p, q) : seen) x y
      _ -> False

checkMinimum :: Assertion
checkMinimum = do
  let reps = [q | q : _ <- Matrix.groups]
  length reps @?= 111
  forM_ [(p, q) | p : rest <- tails reps, q <- rest] $ \(p, q) ->
    assertBool (show (p, q)) (separate [] p q)

checkTable :: Assertion
checkTable = do
  let arms = [((q, b), e) | (q, (z, o)) <- IntMap.toList edges, (b, e) <- [(False, z), (True, o)]]
  (IntMap.size edges, Matrix.machine.output) @?= (111, Halting (83, False))
  fst (edges IntMap.! 0) @?= (True, R, 1)
  [slot | (slot, (_, _, d)) <- arms, d < 0] @?= [(83, False)]
  assertBool "bad matrix target" $ all (\(_, (_, _, d)) -> d >= -1 && d < 111) arms
  let blank = (0, 0, Set.empty)
  walk 300 Matrix.startPass blank @?= (174, register 8 8)
  walk 3000 Matrix.enter blank @?= (2674, board 8 8)
  let (steps, next) = walk 8080 (-1) blank
  (steps, next) @?= (8080, register 64 4)
  walk 5000000 Matrix.enter next @?= (4913980, board 64 4)

-- Replay every instruction using a bounded tape up to the first cover.
replayCover :: Int -> (Int, Int, Set.IntSet, Set.IntSet)
replayCover limit = runST $ do
  cells <- newArray (-1024, 90000) 0 :: ST s (STUArray s Int Int)
  used <- newArray (bounds arms) False :: ST s (STUArray s Int Bool)
  let go !n !q !x
        | n == 0 || q < 0 = do
            tapeBits <- getAssocs cells
            visits <- getAssocs used
            pure (q, x, Set.fromList [x-i | (i, 1) <- tapeBits],
                        Set.fromList [i | (i, True) <- visits])
        | otherwise = do
            b <- readArray cells x
            let i = 2*q+b
                (w, d, target) = arms ! i
            writeArray used i True
            writeArray cells x (fromEnum w)
            go (n-1) target (if d == R then x+1 else x-1)
  go limit 0 0
  where
    arms :: Array Int Edge
    arms = listArray (0, 2*IntMap.size edges-1) [e | (z, o) <- IntMap.elems edges, e <- [z,o]]

checkCover :: Assertion
checkCover = do
  let xs = iterate (cut 30) (seed 30) !! 14
      (q, x, cells, used) = replayCover 1171235980
      parent i r = reverse xs !! (3+60*i+r)
      needed = [0,1,2,14] ++ replicate 12 1
  x @?= 83584
  used @?= Set.delete (2*83) (Set.fromList [0..221])
  (q, 0, cells) @?= tape Matrix.enter (take 874 xs) 125 64 4
  drop 874 xs @?= replicate 31 3
  length (matrix 30 xs) @?= length needed
  forM_ (zip [0..] needed) $ \(j, height) ->
    forM_ [0 .. height-1] $ \r -> parent j r @?= 65

checkFeedback :: Assertion
checkFeedback = do
  forM_ [8,12,16,20] $ \w -> do
    forM_ [0,1,4,5,8,9] $ \p -> do
      let (_, seedTape) = walk 150000 Matrix.enter (register w p)
      seedTape @?= board w (if p == 0 then w+1 else p)
    forM_ [1,4,5,8,9] $ \p -> do
      let (_, finished@(q, _, _)) = walk 500 Matrix.startPass (tape Matrix.enter [3] 33 w p)
      if p == 1 then q @?= -1 else finished @?= register (w+40) (p-4)

checkRewrite :: Assertion
checkRewrite = forM_ [2,4,6,8] $ \h -> do
  let w = 2*h+4
      step [] = []
      step [_] = []
      step fields@(v : vs) = cut h (fields ++ replicate (v-4-length vs) 3)
      path = takeWhile (not . null) (iterate step (replicate h (w+1)))
      d = 4*h
      cases = take 12 path ++ [[3, w+1, 3], [w+1, 3, w+1, 3, w+1, 3]]
        ++ [[d+5, 3, 3, d+5, 3, w+1, 3, d+5] ++ replicate d 3]
  forM_ cases $ \fields -> case fields of
    v : _ : _ -> do
      let g = 4*w-3
          pad = max 0 (v-3-length fields)
          gap = if v == 3 then g+4 else g-4*pad
          (_, result) = walk 1500000 Matrix.enter (tape Matrix.enter fields g w 5)
      result @?= tape Matrix.enter (step fields) gap w 5
    _ -> pure ()

tests :: TestTree
tests = testGroup "matrix feedback"
  [ testCase "each slot rewrite contains the raw PX cut" checkSlots
  , testCase "minimum under phase merging" checkMinimum
  , testCase "packed table and two seeds from blank" checkTable
  , testCase "reach the height 30 ancestor cover from blank" checkCover
  , testCase "print, replenish, decrement and halt" checkFeedback
  , testCase "binary field cuts, padding and gap accounting" checkRewrite
  ]
