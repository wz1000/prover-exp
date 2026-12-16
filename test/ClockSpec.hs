module ClockSpec (tests) where

import Control.Monad (forM_, when)
import Data.Array (Array, listArray, (!))
import Data.IntSet qualified as Set
import Data.List (tails)
import Data.Text (Text)
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, testCase, (@?=))

import Binary
import Clock (argument, enter, machine, returning)
import Clock qualified
import Kernel.Tree

type Tape = (Int, Int, Set.IntSet)

rows :: Array Int (Edge, Edge)
rows = listArray (0, length machine.table - 1) machine.table

run :: Bool -> Int -> Tape -> Tape
run boundary = go
  where
    go !left t@(q, x, cells)
      | left == 0 || q == -1 = t
      | otherwise =
          let (b,d,next) = (if Set.member x cells then snd else fst) (rows ! q)
              cells' = (if b then Set.insert else Set.delete) x cells
              x' = if d == R then x+1 else x-1
              t' = (next, x', cells')
              call = next == enter && Set.member x' cells'
          in if boundary && (call || next == returning) && next /= q
             then t' else go (left-1) t'

ones :: Int -> String
ones n = replicate n '1'

root :: String
root = "101"

tape :: Int -> String -> Int -> Int -> Int -> Tape
tape q frames i h x = (q, 0, Set.fromList [j | (j,'1') <- zip [-length prefix..] bits])
  where
    prefix = frames ++ "0" ++ ones h
    bits = prefix ++ "10" ++ ones (i+1) ++ "0" ++ ones x

check :: Tape -> Tape -> Assertion
check start want = do
  let (q, x, cells) = run True 5000 start
  assertEqual (show (start, want)) want (q, 0, Set.map (subtract x) cells)

boot :: Assertion
boot = do
  (length machine.table, machine.output) @?= (68, Halting (5, True))
  fst (rows ! 0) @?= (True,R,1)
  let edges = [((q,b),d) | (q,(z,o)) <- zip [0..] machine.table,
                            (b,(_,_,d)) <- [(False,z),(True,o)]]
  [s | (s,d) <- edges, d == -1] @?= [(5 :: Int, True)]
  assertBool "bad clock target" (all (\(_,d) -> -1 <= d && d < length machine.table) edges)
  check (0,0,Set.empty) (tape enter root (argument+1) 0 argument)

boundarySteps :: Assertion
boundarySteps = forM_ [0..5] $ \i -> forM_ [0..5] $ \h -> forM_ [0..8] $ \x -> do
  forM_ [root, root ++ "0", root ++ "0010111001"] $ \p -> do
    let call = tape enter p i h x
    if h > 0 then check call (tape enter (p ++ "0") i (h-1) x)
      else if i > 0 then check call (tape enter (p ++ "001") (i-1) x x)
      else check call (tape returning p 0 0 (x+2))
    let pop frame = tape returning (p ++ frame) i h x
    check (pop "001") (tape returning p (i+1) 0 (x+1))
    when (x > 0) $
      check (pop "0") (tape enter (p ++ "0" ++ ones (x+1)) i h x)
    check (pop "011") (tape returning p i (h+1) (x+1))
    forM_ [2..6] $ \j -> check (pop ("0" ++ ones (j+1))) (tape enter (p ++ "0" ++ ones j) i h x)
  let final@(_,_,expected) = tape returning root i h x
      (end,_,cells) = run True 100 final
  (end,cells) @?= (-1,expected)

tests :: (Text -> IO (Text -> [Tree] -> IO Tree)) -> TestTree
tests loadFunctions = testGroup "reflection clock"
  [ testCase "blank tape and unique halt" boot
  , testCase "minimum under phase merging" $ do
      let reps = [q | q : _ <- Clock.groups]
      length reps @?= 68
      forM_ [(p,q) | p : rest <- tails reps, q <- rest] $ \(p,q) ->
        assertBool (show (p,q)) (Clock.separate p q)
  , testCase "each call and return" boundarySteps
  , testCase "complete executions match PX" $ do
      px <- Text.readFile "examples/Shared/BusyBeaver/loopclock.px" >>= loadFunctions
      forM_ [(0,0,8),(0,1,5),(1,0,1),(2,0,0)] $ \(i,h,n) -> forM_ [0..n] $ \x -> do
        expected <- px "loopClock" [numeral i :. numeral h, numeral 1, numeral x]
        let (q,_,cells) = run False 100000 (tape enter root i h x)
            lastCell = Set.findMax cells
            result = length (takeWhile (`Set.member` cells) [lastCell,lastCell-1..])
        q @?= -1
        numeral result @?= expected
  ]
