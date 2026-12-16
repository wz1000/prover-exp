module ClockSpec (tests) where

import Control.Monad (forM_, when)
import Data.Array (Array, listArray, (!))
import Data.IntSet qualified as Set
import Data.List (intercalate, tails)
import Data.Text (Text)
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase, (@?=))

import Binary
import BranchClock qualified as Branch
import Clock qualified
import DepthClock qualified as Depth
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
run layout boundary = runTable layout.machine stop
  where
    stop q b = boundary && ((q == layout.enter && b) || q == layout.returning)

runTable :: Machine -> (Int -> Bool -> Bool) -> Int -> Tape -> Tape
runTable m stop = go
  where
    rows :: Array Int (Edge, Edge)
    rows = listArray (0, length m.table - 1) m.table
    go !left t@(q, x, cells)
      | left == 0 || q == -1 = t
      | otherwise =
          let (b,d,next) = (if Set.member x cells then snd else fst) (rows ! q)
              cells' = (if b then Set.insert else Set.delete) x cells
              x' = if d == R then x+1 else x-1
              t' = (next, x', cells')
          in if next /= q && stop next (Set.member x' cells')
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

depthTape :: Int -> String -> Int -> [Int] -> Int -> Tape
depthTape q p ceilingLevel levels x = (q, 0, Set.fromList [i | (i,'1') <- zip [-length p-2..] bits])
  where
    deltas = zipWith (-) (levels ++ [ceilingLevel]) (0:levels)
    word = intercalate "0" [ones (k+1) | k <- deltas]
    bits = p ++ "00" ++ word ++ "00" ++ ones (2*x+1)

depthBoundary :: Tape -> Tape -> Assertion
depthBoundary start want = do
  let stop state b = b && (state == Depth.enter || state == Depth.returning)
      (q, x, cells) = runTable Depth.machine stop 100000 start
  assertEqual (show start) want (q, 0, Set.map (subtract x) cells)

depthBoot :: Assertion
depthBoot = do
  let m = Depth.machine
      n = Depth.argument
      edges = [((q,b),d) | (q,(z,o)) <- zip [0::Int ..] m.table, (b,(_,_,d)) <- [(False,z),(True,o)]]
  (length m.table, m.output) @?= (99, Halting (7,True))
  [slot | (slot,d) <- edges, d == -1] @?= [(7,True)]
  assertBool "bad depth target" (all (\(_,d) -> -1 <= d && d < 99) edges)
  depthBoundary (0,0,Set.empty) (depthTape Depth.enter "110" (n+2) [n+2] n)
  forM_ [0..64] $ \y -> do
    let first = depthTape Depth.returning "110" (n+2) [n+2] y
        prefix = "111000" ++ ones (n+4) ++ "0"
    depthBoundary first (depthTape Depth.enter prefix (2*y) [2*y] n)
    let lastReturn@(_,_,expected) = depthTape Depth.returning prefix (2*y) [2*y] (y+2)
        (q,_,cells) = runTable m (\_ _ -> False) 100 lastReturn
    (q,cells) @?= (-1,expected)

depthSteps :: Assertion
depthSteps =
  forM_ ["110", "1110", "11000", "110111", "1101" ++ reps 4 ++ "00"] $ \p ->
    forM_ [[], [0], [1], [2], [0,1], [1,1,3], [0,0,0,0], [3,4,8], [6,6,6,8]] $ \w ->
      forM_ [0,3] $ \extra -> forM_ [0..8] $ \x -> do
        let d = maximum (0:w) + extra
            enter s = depthTape Depth.enter s d
            done s = depthTape Depth.returning s d
        case w of
          [] -> depthBoundary (enter p w x) (done p w (x+2))
          0:rest -> depthBoundary (enter p w x) (enter (p ++ "00") rest x)
          k:rest -> do
            let smaller = replicate (x+1) (k-1) ++ rest
            depthBoundary (enter p w x) (enter (p ++ "1") smaller x)
            depthBoundary (done (p ++ "1") smaller (x+3)) (done p w (x+4))
        when (x > 0) $ depthBoundary (done (p ++ "00") w x) (enter (p ++ reps x) w x)
        depthBoundary (done (p ++ reps 1) w x) (depthTape Depth.returning p d (0:w) (x+1))
        forM_ [2..6] $ \j ->
          depthBoundary (done (p ++ reps j) w x) (enter (p ++ reps (j-1)) w x)
  where
    reps j = "0010" ++ concat (replicate j "10")

depthExecutions :: Loader -> Assertion
depthExecutions loadFunctions = do
  px <- Text.readFile "examples/Shared/BusyBeaver/reflectionclock.px" >>= loadFunctions
  let tasks = [([],6),([0],8)] ++ [([k],0) | k <- [1..12]]
  forM_ tasks $ \(w,limit) -> forM_ [0..limit] $ \x -> do
    let d = maximum (0:w)
        word = foldr ((:.) . numeral) Nil w
        (q,_,cells) = runTable Depth.machine (\_ _ -> False) 1000000 (depthTape Depth.enter "1110" d w x)
        end = Set.findMax cells
        width = length (takeWhile (`Set.member` cells) [end,end-1..])
        result = (width-1) `div` 2
        (_,_,want) = depthTape Depth.returning "1110" d w result
    assertEqual (show (w,x)) (-1,want) (q,cells)
    expected <- px "depthCalls" [word,numeral 1,numeral x]
    numeral result @?= expected
  let n = Depth.argument
      first = depthTape Depth.returning "110" (n+2) [n+2] 0
      (end,_,bits) = runTable Depth.machine (\_ _ -> False) 100000 first
      lastBit = Set.findMax bits
      width = length (takeWhile (`Set.member` bits) [lastBit,lastBit-1..])
  end @?= -1
  answer <- px "depthCalls" [Zero :. Nil,numeral 1,numeral n]
  numeral ((width-1) `div` 2) @?= answer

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
  , testCase "depth clock boot, feedback and halt" depthBoot
  , testCase "depth clock call and return for arbitrary levels" depthSteps
  , testCase "depth clock complete runs match PX" (depthExecutions loadFunctions)
  ]
  where
    branchTests seed states = testGroup ("branching at " ++ show (Branch.argument seed))
      [ testCase "blank tape and unique halt" (boot (branch seed) states (33,False))
      , testCase "each call and return" (boundarySteps (branch seed))
      , testCase "complete executions match PX" $
          complete loadFunctions (branch seed) "branchclock.px" "branchClock" [(0,0,8),(0,1,5),(1,0,0)]
      ]
