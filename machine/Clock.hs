module Clock (machine, argument, enter, returning) where

import Binary
import Data.List (nub, sort)
import Data.Map.Strict qualified as Map

data Q
  = Boot | B2 | B3 | B4 | B5 | B6 | B7 | B8 | B9 | B10 | B11 | B12 | B13 | B14 | B15 | B16 | B17
  | Start | Seek | BackI | Enter | MoreH | Down | Drop | EndH
  | Alone | Gap | FirstI | MoreI | Plus | Plus2 | Back | ReturnI
  | EraseI | MarkLimit | ClearH | PassTag | KeepGap | Shift | Pad | Advance | Extra | RewindX
  | SplitI | AcrossI | ExtendH | CopyH | AppendH | RewindH | ResumeH | RestartH
  | Returning | Frame | Top | Third | Inspect
  | MakeCount | SplitH | AcrossH | CutI | CrossI | Extend | Copy | Append | Rewind | Resume | OverI | Restart
  | Dec1 | Dec2 | Dec3 | ShiftH | ShrinkH | FillI | ShiftI | ShrinkI | FillX | ShiftX | Trim
  | Last1 | Last2 | Last3 | GrowH | SkipH | CutH | PassH | GrowI | SkipI | ReduceI | PassI | GrowX | ReduceX
  | ShiftToEnd | CutX
  | RestoreH | ClearTag | Join | Forward | Take | Slide | MoveI | RemoveI | AddX | MoveX | RemoveX | Retreat | LeftI
  | Finish | RestoreI | Increment | Halt
  deriving stock (Enum, Bounded, Eq, Ord)

argument :: Int
argument = 4

seed :: [Bit]
seed = [True,False,True,False,True,False] ++ replicate (argument+2) True ++ [False] ++ replicate argument True

enter, returning :: Int
enter = index Enter
returning = index Returning

type Arm = Maybe (Bit, Move, Q)

l0, l1, r0, r1 :: Q -> Arm
l0 q = Just (False, L, q)
l1 q = Just (True, L, q)
r0 q = Just (False, R, q)
r1 q = Just (True, R, q)

-- P 0 H 0 I 0 X, with the head on the last one of H.
row :: Q -> (Arm, Arm)
row q = case q of
  Halt -> (bad, bad)
  Start -> (l0 Seek, bad)
  Seek -> (l0 BackI, l1 Seek)
  BackI -> (l0 Enter, l1 BackI)
  Enter -> (bad, l1 MoreH)
  MoreH -> (r0 Alone, l1 Down)
  Down -> (r0 Drop, l1 Down)
  Drop -> (bad, r0 EndH)
  EndH -> (l0 Enter, r1 EndH)
  Alone -> (bad, r1 Gap)
  Gap -> (r0 FirstI, bad)
  FirstI -> (bad, r1 MoreI)
  MoreI -> (r0 Plus, l1 EraseI)
  Plus -> (r1 Plus2, r1 Plus)
  Plus2 -> (l1 Back, bad)
  Back -> (l0 ReturnI, l1 Back)
  ReturnI -> (l0 Returning, l1 ReturnI)

  -- Decrease I and copy X into the new height.
  EraseI -> (bad, l0 MarkLimit)
  MarkLimit -> (l1 ClearH, bad)
  ClearH -> (bad, r0 PassTag)
  PassTag -> (bad, r1 KeepGap)
  KeepGap -> (r0 Shift, bad)
  Shift -> (bad, r0 Pad)
  Pad -> (r1 Advance, r1 Pad)
  Advance -> (l0 RestartH, r0 Extra)
  Extra -> (l1 RewindX, r1 Extra)
  RewindX -> (l0 RestartH, l1 RewindX)
  SplitI -> (bad, r0 AcrossI)
  AcrossI -> (r1 ExtendH, r1 AcrossI)
  ExtendH -> (l0 BackI, r0 CopyH)
  CopyH -> (r0 AppendH, r1 CopyH)
  AppendH -> (l1 RewindH, r1 AppendH)
  RewindH -> (l0 ResumeH, l1 RewindH)
  ResumeH -> (l0 RestartH, l1 ResumeH)
  RestartH -> (r1 SplitI, l1 RestartH)

  Returning -> (l0 Frame, l1 Returning)
  Frame -> (r0 MakeCount, l1 Top)
  Top -> (l0 Inspect, l1 Third)
  Inspect -> (r0 RestoreH, r1 Halt)
  Third -> (r0 Last1, r1 Dec1)

  -- Turn a waiting frame into X outstanding calls.
  MakeCount -> (r1 SplitH, bad)
  SplitH -> (bad, r0 AcrossH)
  AcrossH -> (r1 CutI, r1 AcrossH)
  CutI -> (bad, r0 CrossI)
  CrossI -> (r1 Extend, r1 CrossI)
  Extend -> (l0 BackI, r0 Copy)
  Copy -> (r0 Append, r1 Copy)
  Append -> (l1 Rewind, r1 Append)
  Rewind -> (l0 Resume, l1 Rewind)
  Resume -> (l0 OverI, l1 Resume)
  OverI -> (l0 Restart, l1 OverI)
  Restart -> (r1 SplitH, l1 Restart)

  -- Shorten the count by shifting the suffix left.
  Dec1 -> (bad, r1 Dec2)
  Dec2 -> (bad, r0 Dec3)
  Dec3 -> (r1 ShiftH, bad)
  ShiftH -> (l1 ShrinkH, r1 ShiftH)
  ShrinkH -> (bad, r0 FillI)
  FillI -> (bad, r1 ShiftI)
  ShiftI -> (l1 ShrinkI, r1 ShiftI)
  ShrinkI -> (bad, r0 FillX)
  FillX -> (bad, r1 ShiftX)
  ShiftX -> (l0 Trim, r1 ShiftX)
  Trim -> (bad, l0 Seek)

  -- The last repetition restores H and increments X.
  Last1 -> (bad, r1 Last2)
  Last2 -> (bad, r1 Last3)
  Last3 -> (r1 GrowH, bad)
  GrowH -> (l0 SkipH, r1 GrowH)
  SkipH -> (bad, l1 CutH)
  CutH -> (bad, r0 PassH)
  PassH -> (bad, r1 GrowI)
  GrowI -> (r1 SkipI, bad)
  SkipI -> (l0 ReduceI, r1 SkipI)
  ReduceI -> (bad, l1 PassI)
  PassI -> (bad, r0 GrowX)
  GrowX -> (bad, r1 ReduceX)
  ReduceX -> (r1 ShiftToEnd, bad)
  ShiftToEnd -> (l0 CutX, r1 ShiftToEnd)
  CutX -> (bad, l0 Back)

  -- Pop a limit frame, consuming the whole temporary height.
  RestoreH -> (r1 ClearTag, bad)
  ClearTag -> (bad, r0 Join)
  Join -> (r1 Forward, bad)
  Forward -> (l0 Take, r1 Forward)
  Take -> (r0 Finish, r0 Slide)
  Slide -> (r1 MoveI, bad)
  MoveI -> (l1 RemoveI, r1 MoveI)
  RemoveI -> (bad, r0 AddX)
  AddX -> (bad, r1 MoveX)
  MoveX -> (l0 RemoveX, r1 MoveX)
  RemoveX -> (bad, l0 Retreat)
  Retreat -> (l0 LeftI, l1 Retreat)
  LeftI -> (l0 Take, l1 LeftI)
  Finish -> (r1 RestoreI, bad)
  RestoreI -> (r0 Increment, r1 RestoreI)
  Increment -> (l1 Back, r1 Increment)
  p -> (Just (seed !! fromEnum p, R, succ p), bad)
  where bad = Nothing

groups :: [[Q]]
groups =
  [ [EraseI,Boot], [Last2,B2,Gap,Dec1], [FirstI,B3], [Down,B4], [Drop,B5]
  , [Inspect,B6,KeepGap], [Shift,B7,RestoreH], [PassI,B8,ClearTag], [Trim,B9], [RemoveI,B10]
  , [ReduceI,B11], [RemoveX,B12], [Frame,B13], [Restart,B14,MakeCount], [SplitH,B15]
  , [RestartH,B16], [SplitI,B17], [Seek], [BackI], [MoreH], [EndH], [Alone,Third,Last1]
  , [MoreI], [Plus,AcrossH], [CutI,Plus2], [Back], [ReturnI], [ClearH,Take], [PassTag,Slide]
  , [Pad], [Advance], [Extra], [RewindX,ResumeH], [AcrossI], [ExtendH], [CopyH], [AppendH]
  , [RewindH], [Returning], [Top], [CrossI], [Extend], [Copy], [Append], [Rewind], [Resume]
  , [OverI], [CutH,Dec2,Last3], [PassH,Dec3], [ShiftH], [ShrinkH,Finish], [ShiftI,FillI]
  , [ShrinkI,ReduceX], [FillX,ShiftX], [GrowH], [CutX,GrowI], [SkipI], [GrowX,Join]
  , [ShiftToEnd], [Forward], [MoveI], [AddX,MoveX], [Retreat], [LeftI], [RestoreI]
  , [Increment], [Enter,Start], [SkipH,MarkLimit]
  ]

index :: Q -> Int
index Halt = -1
index q = addresses Map.! q
  where
    addresses = Map.fromList [(p, i) | (i, group) <- zip [0..] groups, p <- group]

machine :: Machine
machine
  | sort (Halt : concat groups) /= [minBound .. maxBound] = error "invalid clock packing"
  | length seed /= fromEnum Start = error "invalid clock seed"
  | otherwise = Machine (map build groups) (Halting (index Inspect, True))
  where
    build group = (choose (map fst rows), choose (map snd rows))
      where rows = map row group
    choose arms = case nub [(b, d, index q) | Just (b, d, q) <- arms] of
      [edge] -> edge
      [] -> error "unused clock arm"
      _ -> error "incompatible clock phases"
