module BranchClock (Seed (..), machine, argument, enter, returning, groups, separate) where

import Binary
import Packing qualified

data Seed = Four | Eight
  deriving stock (Eq, Show)

argument :: Seed -> Int
argument Four = 4
argument Eight = 8

data Q
  = B1 | B2 | B3 | B4 | B5 | B6 | B7 | B8 | B9 | B10 | B11 | B12
  | B13 | B14 | B15 | B16 | B17 | B18 | B19 | B20 | B21 | B22 | B23 | B24
  | Start | Seek | BackI | Enter | MoreH | Down | Drop | EndH
  | Alone | Gap | FirstI | MoreI | Plus | Plus2 | Back | ReturnI
  | SplitI | AcrossI | ExtendH | CopyH | AppendH | RewindH | ResumeH | RestartH
  | Returning | Frame | Top | Third | Fourth
  | MakeCount | SplitH | AcrossH | CutI | CrossI | Extend | Copy | Append | Rewind | Resume | OverI | Restart
  | Dec0 | Dec1 | Dec2 | Dec3 | ShiftH | ShrinkH | FillI | ShiftI | ShrinkI | FillX | ShiftX | Trim
  | Last0 | Last1 | Last2 | Last3 | GrowH | SkipH | SkipH2 | CutH | PassH | PassH2 | GrowI
  | SkipI | ReduceI | ReduceI2 | PassI | GrowX | GrowX2 | ReduceX | ShiftToEnd | CutX | CutAgain
  | StepTag | StepGap | Forward | EraseH | CheckK | Slide
  | Finish | RestoreI | Increment | MakeX | EndX | Halt
  deriving stock (Enum, Bounded, Eq, Ord, Show)

first :: Seed -> Q
first Four = B9
first Eight = B1

type Arm = Maybe (Bit, Move, Q)

l0, l1, r0, r1 :: Q -> Arm
l0 q = Just (False, L, q)
l1 q = Just (True, L, q)
r0 q = Just (False, R, q)
r1 q = Just (True, R, q)

-- P 0 H 0 I 0 X, with the head on the last one of H.
row :: Seed -> Q -> (Arm, Arm)
row size q = case q of
  Halt -> (bad, bad)
  Start -> (l1 Seek, bad)
  Seek -> (l0 BackI, l1 Seek)
  BackI -> (l0 Enter, l1 BackI)
  Enter -> (l0 CheckK, l1 MoreH)
  MoreH -> (r0 Alone, l1 Down)
  Down -> (r0 Drop, l1 Down)
  Drop -> (bad, r0 EndH)
  EndH -> (l0 Enter, r1 EndH)
  Alone -> (bad, r1 Gap)
  Gap -> (r0 FirstI, bad)
  FirstI -> (bad, r1 MoreI)
  MoreI -> (r0 Plus, r0 AcrossI)
  Plus -> (r1 Plus2, r1 Plus)
  Plus2 -> (l1 Back, bad)
  Back -> (l0 ReturnI, l1 Back)
  ReturnI -> (l0 Returning, l1 ReturnI)

  -- The first bit of I starts the height. Copy the remaining x+1 bits of X.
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
  Top -> (r0 StepTag, l1 Third)
  Third -> (r1 Halt, l1 Fourth)
  Fourth -> (r0 Last0, r1 Dec0)

  -- A count of r calls uses r+2 ones.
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
  Dec0 -> (bad, r1 Dec1)
  Dec1 -> (bad, r1 Dec2)
  Dec2 -> (bad, r0 Dec3)
  Dec3 -> (r1 ShiftH, bad)
  ShiftH -> (l0 ShrinkH, r1 ShiftH)
  ShrinkH -> (bad, r0 FillI)
  FillI -> (r1 ShiftI, bad)
  ShiftI -> (l1 ShrinkI, r1 ShiftI)
  ShrinkI -> (bad, r0 FillX)
  FillX -> (bad, r1 ShiftX)
  ShiftX -> (l0 Trim, r1 ShiftX)
  Trim -> (bad, l0 Seek)

  -- The last repetition restores H and increments X.
  Last0 -> (bad, r1 Last1)
  Last1 -> (bad, r1 Last2)
  Last2 -> (bad, r1 Last3)
  Last3 -> (r1 GrowH, bad)
  GrowH -> (l0 SkipH, r1 GrowH)
  SkipH -> (bad, l1 SkipH2)
  SkipH2 -> (bad, l1 CutH)
  CutH -> (bad, r0 PassH)
  PassH -> (bad, r1 PassH2)
  PassH2 -> (bad, r1 GrowI)
  GrowI -> (r1 SkipI, bad)
  SkipI -> (l0 ReduceI, r1 SkipI)
  ReduceI -> (bad, l1 ReduceI2)
  ReduceI2 -> (bad, l1 PassI)
  PassI -> (bad, r0 GrowX)
  GrowX -> (bad, r1 GrowX2)
  GrowX2 -> (bad, r1 ReduceX)
  ReduceX -> (r1 ShiftToEnd, bad)
  ShiftToEnd -> (l0 CutX, r1 ShiftToEnd)
  CutX -> (bad, l0 CutAgain)
  CutAgain -> (bad, l0 Back)

  -- A double zero routes the shared shift back to CheckK.
  StepTag -> (bad, r1 StepGap)
  StepGap -> (r0 Forward, bad)
  Forward -> (l0 EraseH, r1 Forward)
  EraseH -> (bad, l0 CheckK)
  CheckK -> (r0 Finish, r0 Slide)
  Slide -> (r0 FillI, bad)
  Finish -> (r1 RestoreI, bad)
  RestoreI -> (r1 Increment, bad)
  Increment -> (l1 MakeX, r1 Increment)
  MakeX -> (bad, r0 EndX)
  EndX -> (bad, l1 Back)
  p -> (Just (seed !! (fromEnum p - fromEnum (first size)), R, succ p), bad)
  where
    bad = Nothing
    n = argument size
    seed = [True,True,False,True,False] ++ replicate (n+2) True ++ [False] ++ replicate n True

groups :: Seed -> [[Q]]
groups Four =
  [ [B9,Trim], [B10,SkipH], [Down,B11], [B12,Drop], [Frame,B13], [B14,MakeCount,Restart]
  , [B15,SplitH], [B19,ShrinkH,CutH], [MoreH,B20], [B21,Alone], [B22,ReduceI2], [B23,MakeX]
  , [Start,PassI], [Seek], [BackI], [Enter], [EndH], [CheckK,Gap], [Finish,FirstI]
  , [MoreI,SplitI], [Plus,AcrossH], [Plus2,CutI], [Back,EndX], [ReturnI], [AcrossI]
  , [ExtendH], [CopyH], [AppendH], [RewindH], [ResumeH], [RestartH], [Returning], [Top,Slide]
  , [Third], [Fourth,GrowX], [CrossI], [Extend], [Copy], [Append], [Rewind], [Resume]
  , [OverI], [GrowI,Dec0,Last1,GrowX2], [ReduceX,Dec1,Last2], [Last3,Dec2,ShrinkI]
  , [Dec3,FillX], [ShiftH], [FillI,PassH,StepTag], [ShiftI], [ShiftX], [StepGap,Last0,PassH2]
  , [GrowH], [SkipI], [ShiftToEnd], [Forward], [Increment], [B16,ReduceI], [B17,CutX]
  , [B18,CutAgain], [B24,SkipH2], [RestoreI,EraseH]
  ]
groups Eight =
  [ [B1,RestartH], [B2,SplitI], [Down,B3], [B4,Drop], [Fourth,B5], [B6,Last0,PassH,GrowX2]
  , [B7,EndX], [B10,EraseH], [B13,Alone], [B15,Dec1], [Frame,B16], [B17,MakeCount,Restart]
  , [B18,SplitH], [Seek], [BackI], [Enter], [MoreH], [EndH], [CheckK,Gap], [Finish,FirstI]
  , [MoreI], [Plus,AcrossH], [Plus2,CutI], [Back], [ReturnI], [AcrossI], [ExtendH], [CopyH]
  , [AppendH], [RewindH], [ResumeH], [Returning], [Top,Slide], [Third], [CrossI], [Extend]
  , [Copy], [Append], [Rewind], [Resume], [OverI], [Dec3,GrowX], [ShiftH], [FillI,StepTag]
  , [ShiftI], [ShiftX], [ReduceX,Last1,PassH2], [GrowI,Last2], [GrowH], [SkipI], [ShiftToEnd]
  , [Forward], [Increment], [B8,Dec0], [B9,Dec2,PassI], [B11,ShrinkH], [B12,ShrinkI]
  , [B14,FillX], [B19,Trim], [B20,SkipH], [B21,CutH], [B22,ReduceI], [B23,CutX]
  , [B24,CutAgain], [Start,SkipH2], [Last3,ReduceI2], [StepGap,MakeX], [RestoreI]
  ]

enter, returning :: Seed -> Int
enter size = Packing.address Halt (groups size) Enter
returning size = Packing.address Halt (groups size) Returning

separate :: Seed -> Q -> Q -> Bool
separate size = Packing.separate Halt (row size)

machine :: Seed -> Machine
machine size = Packing.packFrom (first size) Halt filled (groups size) (Third, False)
  where
    filled RestoreI = (r1 Increment, l0 CheckK)
    filled p = row size p
