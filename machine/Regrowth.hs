module Regrowth (regrowth, scanState) where

import Binary
import Data.List (nub)
import Data.Map.Strict qualified as Map

data Phase
  = Seed Int | Halt
  | Scan | Prev | Left2 | Left3 | Leaf1 | Leaf2 | Leaf3 | Leaf4
  | LeafSkip | LeafTest | Inc | Back | Next | Test | Start1 | Start2
  | Start3 | Mark | Seek | Plus | PlSkip | PlTest | PlTail | Raise
  | Ret | From | FromSkip | FromTest | Minus | MiSkip | MiTest | MiTail
  | Lower | Unary | Count | Advance | Return1 | Return2 | RSkip | RTest
  | Bit | Pass0 | Pass0b | Pass1 | Pass1b | Sep0 | Sep1 | Out0
  | Out0b | Out1 | Out1b | Write0 | Write1 | Gap | Gap2 | Prefix
  | Extend | Home | SkipOut | TestOut | Check | Go | SkipSrc | TestSrc
  | Prev1 | Prev2 | TakeO | Done | RestoreD | RestoreF | KeepD | KeepF
  | LeafSkip2 | LeafTest2 | Tick | Fill | Filled | EndRet | EndFlag | LeaveD
  | LeaveF | ExitD | ExitF | ExitAll | E1 | E2 | E3 | E4
  | D1 | D2 | Tag | Ready | Gen | C1 | C2 | C3
  | C4 | Rev3 | Rev2 | Rev1 | Rev0 | Ga | Gb | Gc
  | Grow | Add | SeekGap | Consume | Clean | Odd | Odd2 | Odd3
  deriving stock (Eq, Ord, Show)

type Action = (Bool, Move, Phase)
type Row = (Phase, Maybe Action, Maybe Action)

l0, l1, r0, r1 :: Phase -> Maybe Action
l0 q = Just (False, L, q)
l1 q = Just (True, L, q)
r0 q = Just (False, R, q)
r1 q = Just (True, R, q)

-- Pairs are 11 for open and 01 for close, followed by 01, phase bit, 0, counter.
writer :: [Row]
writer = zipWith put [0 ..] (reverse bits) ++ [(Seed (length bits), r0 Scan, Nothing)]
  where
    bits = replicate 8 True ++ concat (replicate 5 [False, True]) ++ [True, False] ++ replicate 4 True
    put i b = (Seed i, Just (b, L, Seed (i + 1)), Nothing)

control :: [Row]
control =
  -- Read the leading opens and the first close.
  [ (Scan, l1 Prev, r1 Scan)
  , (Prev, r0 D1, l0 Left2)
  , (Left2, Nothing, l1 Left3)
  , (Left3, r0 Leaf1, r1 Start1)
  , (Leaf1, Nothing, r0 Leaf2)
  , (Leaf2, r0 Leaf3, Nothing)
  , (Leaf3, Nothing, r0 Leaf4)
  , (Leaf4, Nothing, r0 LeafSkip)
  , (LeafSkip, r0 LeafTest, r1 LeafTest)
  , (LeafTest, r0 Inc, r1 LeafSkip)
  , (Inc, l1 Back, r1 Inc)
  , (Back, l0 Next, l1 Back)
  , (Next, l0 Test, l1 Test)
  , (Test, r0 Scan, l1 Next)
  -- Mark the parent. Match its end with a unary depth after the counter.
  , (Start1, Nothing, r1 Start2)
  , (Start2, r0 Start3, Nothing)
  , (Start3, Nothing, r1 Mark)
  , (Mark, Nothing, r0 Seek)
  , (Seek, r0 Minus, r1 Plus)
  , (Plus, Nothing, r0 PlSkip)
  , (PlSkip, r0 PlTest, r1 PlTest)
  , (PlTest, r0 PlTail, r1 PlSkip)
  , (PlTail, r0 Raise, r1 PlTail)
  , (Raise, l1 Ret, r1 Raise)
  , (Ret, l0 From, l1 Ret)
  , (From, l0 FromSkip, l1 From)
  , (FromSkip, l0 FromTest, l1 FromTest)
  , (FromTest, r1 Seek, l1 FromSkip)
  , (Minus, Nothing, r0 MiSkip)
  , (MiSkip, r0 MiTest, r1 MiTest)
  , (MiTest, r0 MiTail, r1 MiSkip)
  , (MiTail, r0 Lower, r1 MiTail)
  , (Lower, l0 Unary, r1 Lower)
  , (Unary, l0 Count, l0 Ret)
  -- Move the hole in the counter one place left per copy.
  , (Count, r0 Fill, r0 Advance)
  , (Advance, l1 Return1, Nothing)
  , (Return1, l0 Return2, Nothing)
  , (Return2, l0 RSkip, l1 Return2)
  , (RSkip, l0 RTest, l1 RTest)
  , (RTest, l0 Bit, l1 RSkip)
  -- Copy backwards, inserting between the open prefix and the output.
  , (Bit, l0 Pass0, l1 Pass1)
  , (Pass0, l0 Sep0, l1 Pass0b)
  , (Pass0b, l0 Pass0, l1 Pass0)
  , (Pass1, l0 Sep1, l1 Pass1b)
  , (Pass1b, l0 Pass1, l1 Pass1)
  , (Sep0, Nothing, l1 Out0)
  , (Sep1, Nothing, l1 Out1)
  , (Out0, l1 Write0, l1 Out0b)
  , (Out0b, l0 Out0, l1 Out0)
  , (Out1, l1 Write1, l1 Out1b)
  , (Out1b, l0 Out1, l1 Out1)
  , (Write0, Nothing, l0 Gap)
  , (Write1, Nothing, l1 Gap)
  , (Gap, Nothing, l0 Gap2)
  , (Gap2, Nothing, l1 Prefix)
  , (Prefix, l1 Extend, l1 Prefix)
  , (Extend, r1 Home, Nothing)
  , (Home, r0 SkipOut, r1 Home)
  , (SkipOut, r0 TestOut, r1 TestOut)
  , (TestOut, l0 Check, r1 SkipOut)
  , (Check, r1 Done, r1 Go)
  , (Go, r0 SkipSrc, Nothing)
  , (SkipSrc, r0 TestSrc, r1 TestSrc)
  , (TestSrc, l0 Prev1, r1 SkipSrc)
  , (Prev1, l0 Prev2, l1 Prev2)
  , (Prev2, l0 TakeO, l0 Bit)
  , (TakeO, Nothing, l0 Out1)
  -- Restore the source flags except at its endpoints.
  , (Done, r0 RestoreD, Nothing)
  , (RestoreD, r0 RestoreF, r1 RestoreF)
  , (RestoreF, r1 RestoreD, l1 KeepD)
  , (KeepD, l0 KeepF, l1 KeepF)
  , (KeepF, Nothing, r0 LeafSkip2)
  , (LeafSkip2, r0 LeafTest2, r1 LeafTest2)
  , (LeafTest2, r0 Tick, r1 LeafSkip2)
  , (Tick, l0 Count, r1 Tick)
  -- Restore both endpoints and discard the four surplus prefix bits.
  , (Fill, l1 Filled, Nothing)
  , (Filled, l0 EndRet, Nothing)
  , (EndRet, l0 EndFlag, l1 EndFlag)
  , (EndFlag, l1 LeaveD, l1 EndRet)
  , (LeaveD, l0 LeaveF, l1 LeaveF)
  , (LeaveF, l1 ExitD, l1 LeaveD)
  , (ExitD, l0 ExitF, l1 ExitF)
  , (ExitF, l1 ExitAll, l1 ExitD)
  , (ExitAll, r0 E1, l1 ExitAll)
  , (E1, Nothing, r0 E2)
  , (E2, Nothing, r0 E3)
  , (E3, Nothing, r0 E4)
  , (E4, Nothing, r0 Scan)
  -- Turn the first counter into a new tower, two ticks per level.
  , (D1, Nothing, r0 D2)
  , (D2, Nothing, r0 Tag)
  , (Tag, l1 Halt, r0 Ready)
  , (Ready, r0 Gen, Nothing)
  , (Gen, r1 C1, r1 Gen)
  , (C1, r0 C2, Nothing)
  , (C2, r1 C3, Nothing)
  , (C3, r0 C4, Nothing)
  , (C4, l1 Rev3, Nothing)
  , (Rev3, l0 Rev2, Nothing)
  , (Rev2, Nothing, l1 Rev1)
  , (Rev1, l0 Rev0, Nothing)
  , (Rev0, Nothing, l1 Ga)
  , (Ga, l1 Clean, l0 Gb)
  , (Gb, l1 Odd, l0 Gc)
  , (Gc, l0 Grow, l1 Gc)
  , (Grow, l1 Add, l1 Grow)
  , (Add, r1 SeekGap, Nothing)
  , (SeekGap, r0 Consume, r1 SeekGap)
  , (Consume, l1 Ga, r1 Consume)
  , (Clean, r0 Scan, l1 Clean)
  , (Odd, l1 Odd2, l1 Odd)
  , (Odd2, l1 Odd3, Nothing)
  , (Odd3, r1 Scan, Nothing)
  ]

-- Coincident reads must induce the same physical action.
sharing :: [[Phase]]
sharing =
  [ [Seed 0, KeepF]
  , [Seed 2, Mark]
  , [Seed 3, E4]
  , [Seed 4, Out1b]
  , [Seed 5, Out1]
  , [Seed 6, Write1, Rev2]
  , [Seed 8, Rev0]
  , [Seed 9, Pass1]
  , [Seed 10, Sep1]
  , [Seed 11, Prev2]
  , [Seed 12, TakeO]
  , [Seed 13, Pass0]
  , [Seed 14, Sep0]
  , [Seed 15, Out0b]
  , [Seed 16, Out0]
  , [Seed 17, Write0]
  , [Seed 21, Plus]
  , [Seed 22, Consume]
  , [Seed 23, Ga]
  , [Seed 24, Clean]
  , [Prev, C1]
  , [Left2, Done]
  , [Leaf2, E3]
  , [Leaf3, Tag]
  , [Leaf4, Ready]
  , [Start1, Filled]
  , [Start2, Count]
  , [Start3, Fill]
  , [Minus, Add]
  , [Seed 7, Gap, Rev1]
  , [Gap2, Prefix]
  , [Extend, D2]
  , [Leaf1, Go, E2]
  , [ExitAll, C3]
  , [E1, C4]
  , [D1, C2]
  ]

number :: Phase -> Int
number Halt = -1
number q = ids Map.! representative q
  where
    representative p = Map.findWithDefault p p classes
    classes = Map.fromList [(p, first) | first : rest <- sharing, p <- rest]
    ids = Map.fromList (zip (nub [representative p | (p, _, _) <- writer ++ control]) [0 ..])

scanState :: Int
scanState = number Scan

-- Reflect once to start with 1RB.
regrowth :: Machine
regrowth = Machine rows (Halting (number Tag, False))
  where
    edges = Map.fromListWith agree
      [ ((number p, b), (v, mirror dir, number q))
      | (p, zero, one) <- writer ++ control
      , (b, Just (v, dir, q)) <- [(False, zero), (True, one)] ]
    agree a b
      | a == b = a
      | otherwise = error "incompatible regrowth phases"
    mirror L = R
    mirror R = L
    lastState = maximum [number p | (p, _, _) <- writer ++ control]
    edge p b = Map.findWithDefault (b, R, p) (p, b) edges
    rows = [(edge p False, edge p True) | p <- [0 .. lastState]]
