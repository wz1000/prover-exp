module ClockSpec (tests) where

import Control.Monad (forM_, when)
import Data.Array (Array, listArray, (!))
import Data.IntSet qualified as Set
import Data.List (tails)
import Data.Text (Text)
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase, (@?=))

import Binary
import BranchClock qualified as Branch
import Clock qualified
import Kernel.Tree

type Tape = (Int, Int, Set.IntSet)
type Loader = Text -> IO (Text -> [Tree] -> IO Tree)

data Layout = Layout
  { machine :: Machine
  , enter :: Int
  , returning :: Int
  , argument :: Int
  , offset :: Int
  , root :: String
  , marker :: String
  , final :: String
  }

original :: Layout
original = Layout Clock.machine Clock.enter Clock.returning Clock.argument 0 "101" "001" "101"

branch :: Branch.Seed -> Layout
branch seed = Layout (Branch.machine seed) (Branch.enter seed) (Branch.returning seed)
  (Branch.argument seed) 1 "11" "01" "111"

run :: Layout -> Bool -> Int -> Tape -> Tape
run layout boundary = go
  where
    rows :: Array Int (Edge, Edge)
    rows = listArray (0, length layout.machine.table - 1) layout.machine.table
    go !left t@(q, x, cells)
      | left == 0 || q == -1 = t
      | otherwise =
          let (b,d,next) = (if Set.member x cells then snd else fst) (rows ! q)
              cells' = (if b then Set.insert else Set.delete) x cells
              x' = if d == R then x+1 else x-1
              t' = (next, x', cells')
              call = next == layout.enter && Set.member x' cells'
          in if boundary && (call || next == layout.returning) && next /= q
             then t' else go (left-1) t'

ones :: Int -> String
ones n = replicate n '1'

tape :: Layout -> Int -> String -> Int -> Int -> Int -> Tape
tape layout q frames i h x = (q, 0, Set.fromList [j | (j,'1') <- zip [-length prefix..] bits])
  where
    prefix = frames ++ "0" ++ ones h
    bits = prefix ++ "10" ++ ones (i+1) ++ "0" ++ ones (x+layout.offset)

check :: Layout -> Tape -> Tape -> Assertion
check layout start want = do
  let (q, x, cells) = run layout True 20000 start
  assertEqual (show (start, want)) want (q, 0, Set.map (subtract x) cells)

boot :: Layout -> Int -> Slot -> Assertion
boot layout states slot = do
  let m = layout.machine
      n = layout.argument
      edges = [((q,b),d) | (q,(z,o)) <- zip [0..] m.table,
                            (b,(_,_,d)) <- [(False,z),(True,o)]]
  (length m.table, m.output) @?= (states, Halting slot)
  case m.table of
    (initial,_):_ -> initial @?= (True,R,1)
    [] -> assertFailure "empty table"
  [s | (s,d) <- edges, d == -1] @?= [slot]
  assertBool "bad clock target" (all (\(_,d) -> -1 <= d && d < states) edges)
  check layout (0,0,Set.empty) (tape layout layout.enter layout.root (n+1) 0 n)

boundarySteps :: Layout -> Assertion
boundarySteps l = forM_ [0..l.argument+1] $ \i -> forM_ [0..l.argument+1] $ \h -> forM_ [0..8] $ \x -> do
  let enter = tape l l.enter
      done = tape l l.returning
      reps j = "0" ++ ones (j+1+l.offset)
      step = check l
  forM_ [l.root, l.root ++ "0", l.root ++ l.marker ++ reps 2 ++ l.marker] $ \p -> do
    let call = enter p i h x
    if h > 0 then step call (enter (p ++ "0") i (h-1) x)
      else if i > 0 then step call (enter (p ++ l.marker) (i-1) (x+l.offset) x)
      else step call (done p 0 0 (x+2))
    let pop frame = done (p ++ frame) i h x
    step (pop l.marker) (done p (i+1) 0 (x+1))
    when (x > 0) $ step (pop "0") (enter (p ++ reps x) i h x)
    step (pop (reps 1)) (done p i (h+1) (x+1))
    forM_ [2..6] $ \j -> step (pop (reps j)) (enter (p ++ reps (j-1)) i h x)
  let (_,_,expected) = done l.final i h x
      (end,_,cells) = run l True 100 (done l.root i h x)
  (end,cells) @?= (-1,expected)

complete :: Loader -> Layout -> FilePath -> Text -> [(Int,Int,Int)] -> Assertion
complete loadFunctions l file name cases = do
  px <- Text.readFile ("examples/Shared/BusyBeaver/" ++ file) >>= loadFunctions
  forM_ cases $ \(i,h,n) -> forM_ [0..n] $ \x -> do
    expected <- px name [numeral i :. numeral h, numeral 1, numeral x]
    let (q,_,cells) = run l False 100000 (tape l l.enter l.root i h x)
        lastCell = Set.findMax cells
        result = length (takeWhile (`Set.member` cells) [lastCell,lastCell-1..]) - l.offset
    q @?= -1
    numeral result @?= expected

incompatible :: Show q => Int -> [[q]] -> (q -> q -> Bool) -> Assertion
incompatible states groups separate = do
  let reps = [q | q : _ <- groups]
  length reps @?= states
  forM_ [(p,q) | p : rest <- tails reps, q <- rest] $ \(p,q) ->
    assertBool (show (p,q)) (separate p q)

tests :: Loader -> TestTree
tests loadFunctions = testGroup "reflection clock"
  [ testCase "blank tape and unique halt" (boot original 68 (5,True))
  , testCase "minimum under phase merging" (incompatible 68 Clock.groups Clock.separate)
  , testCase "each call and return" (boundarySteps original)
  , testCase "complete executions match PX" $
      complete loadFunctions original "loopclock.px" "loopClock" [(0,0,8),(0,1,5),(1,0,1),(2,0,0)]
  , testCase "68 incompatible branching phases" $
      incompatible 68 (Branch.groups Branch.Eight) (Branch.separate Branch.Eight)
  , branchTests Branch.Four 61
  , branchTests Branch.Eight 68
  ]
  where
    branchTests seed states = testGroup ("branching at " ++ show (Branch.argument seed))
      [ testCase "blank tape and unique halt" (boot (branch seed) states (33,False))
      , testCase "each call and return" (boundarySteps (branch seed))
      , testCase "complete executions match PX" $
          complete loadFunctions (branch seed) "branchclock.px" "branchClock" [(0,0,8),(0,1,5),(1,0,0)]
      ]
