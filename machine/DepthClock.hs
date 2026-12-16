module DepthClock (machine, enter, returning, argument) where

import Binary
import Packing qualified

argument :: Int
argument = 6

data Q
  = B0 | B1 | B2 | B3 | B4 | B5 | B6 | B7 | B8 | B9 | B10 | B11 | B12 | B13 | B14 | B15 | B16
  | B17 | B18 | B19 | B20 | B21 | B22 | B23 | B24 | B25 | B26 | B27 | B28 | B29 | B30 | Enter
  | Scan | Sense | Back0 | ToFirst | StepIn | First | Drop | Skip | Raise | GapL | FrameL | StartK
  | AdvanceK | CrossK | Plus4 | Plus3 | Plus2 | Plus | Back | BeforeX | LeftV | LeftV0 | GoV
  | Returning | Before | Before2 | Tag | Bottom | Stop | Switch | Turn | Turn2 | Turn3 | Turn4
  | Turn5 | High | CutOld | NextX | NextGap | Reboot | Pop | Gap | Wait | GapW | SkipW | Level
  | AddK | OverK | Erase | EraseTest | Copy | Move01 | Move10 | Move11 | Take | Take2 | OverX
  | Append | OneMore | BackCopy | BackX | BackGap | BackRank | BackRank0 | ToCopy | Last
  | Complete | CompleteGap | FinalRank | FinalRank0 | After | Word | Word1 | Word0 | Header
  | SlideK | SlideK2 | KForward | KZero | GrowK | MoveU | MoveGap | MoveEnd | Replace | TrimRight
  | ShortX | BackE | BeforeE | LeftE | LeftE0 | GoE | NewCount | CountGap | Count | Count0
  | Shrink | Shift | TrimBlock | Forward | ShiftNext | OverTail | TrimX | SeekX | SeekGap | SeekU
  | SeekU0 | Check | Check3 | Check1 | Check2 | NotCount0 | NotCount | ToShrink | ToShrink2
  | Again0 | Again | AgainGap | AgainZero | ToFinish | Finish | FinalShift | FinalTrim
  | FinalForward | FinalNext | Halt
  deriving stock (Enum, Bounded, Eq, Ord, Show)

type Arm = Maybe (Bit, Move, Q)

l0, l1, r0, r1 :: Q -> Arm
l0 q = Just (False, L, q)
l1 q = Just (True, L, q)
r0 q = Just (False, R, q)
r1 q = Just (True, R, q)

row :: Q -> (Arm, Arm)
row q = case q of
  Halt -> (bad, bad)
  B30 -> (l1 BackE, bad)
  -- P 00 ranks 00 X. A final block without a successor is the sentinel.
  Enter -> (bad, r1 Scan)
  Scan -> (r0 Sense, r1 Scan)
  Sense -> (r0 Plus4, l1 Back0)
  Back0 -> (l0 ToFirst, bad)
  ToFirst -> (r0 StepIn, l1 ToFirst)
  StepIn -> (bad, r1 First)
  First -> (l0 Drop, l1 Raise)
  Drop -> (bad, r0 Skip)
  Skip -> (r0 Enter, bad)
  Raise -> (bad, l1 GapL)
  GapL -> (l0 FrameL, bad)
  FrameL -> (r1 StartK, bad)
  StartK -> (r0 AdvanceK, bad)
  AdvanceK -> (bad, r0 CrossK)
  CrossK -> (r0 Copy, r1 CrossK)

  -- The empty program adds two to the input.
  Plus4 -> (r1 Plus3, r1 Plus4)
  Plus3 -> (r1 Plus2, bad)
  Plus2 -> (r1 Plus, bad)
  Plus -> (l1 Back, r1 Plus)
  Back -> (l0 BeforeX, l1 Back)
  BeforeX -> (l0 LeftV, bad)
  LeftV -> (l0 LeftV0, l1 LeftV)
  LeftV0 -> (r0 GoV, l1 LeftV)
  GoV -> (r0 Returning, bad)

  -- Read the frame from the right.
  Returning -> (bad, l1 Before)
  Before -> (l0 Before2, bad)
  Before2 -> (l0 Tag, bad)
  Tag -> (l0 Bottom, r0 Level)
  Bottom -> (r0 Wait, l1 Stop)
  Stop -> (r0 Pop, l1 Switch)

  -- Use the first answer as the second depth.
  Switch -> (r1 Turn, r1 Halt)
  Turn -> (bad, r1 Turn2)
  Turn2 -> (bad, r1 Turn3)
  Turn3 -> (r0 Turn4, bad)
  Turn4 -> (r0 Turn5, bad)
  Turn5 -> (r0 High, bad)
  High -> (r1 CutOld, r1 High)
  CutOld -> (bad, r0 NextX)
  NextX -> (r0 NextGap, bad)
  NextGap -> (r0 Reboot, bad)
  Reboot -> (r0 B15, r1 Reboot)
  Pop -> (bad, r0 Gap)
  Gap -> (r0 ToShrink2, bad)
  Wait -> (r0 GapW, bad)
  GapW -> (r0 SkipW, bad)
  SkipW -> (r0 Copy, bad)

  -- Undo a lift by removing the lower levels.
  Level -> (r0 AddK, bad)
  AddK -> (r1 OverK, bad)
  OverK -> (r0 Erase, r1 OverK)
  Erase -> (bad, r0 EraseTest)
  EraseTest -> (r0 Erase, l1 SeekU)

  -- Shift the suffix by two. Move one pair of X across the gap.
  Copy -> (bad, r0 Move01)
  Move01 -> (r0 Move10, r0 Move11)
  Move10 -> (r1 Take, r1 Move01)
  Move11 -> (r1 Move10, r1 Move11)
  Take -> (bad, r0 Take2)
  Take2 -> (r0 Last, r0 OverX)
  OverX -> (r0 Append, r1 OverX)
  Append -> (r1 OneMore, r1 Append)
  OneMore -> (l1 BackCopy, bad)
  BackCopy -> (l0 BackX, l1 BackCopy)
  BackX -> (l0 BackGap, l1 BackX)
  BackGap -> (l0 BackRank, bad)
  BackRank -> (l0 BackRank0, l1 BackRank)
  BackRank0 -> (r1 ToCopy, l1 BackRank)
  ToCopy -> (r0 Copy, bad)

  -- The last input bit is unpaired.
  Last -> (l1 Complete, r1 Last)
  Complete -> (l0 CompleteGap, l1 Complete)
  CompleteGap -> (l0 FinalRank, bad)
  FinalRank -> (l0 FinalRank0, l1 FinalRank)
  FinalRank0 -> (l0 After, l1 FinalRank)
  After -> (l0 Word, bad)

  -- The prefix distinguishes a new count from a lifted call.
  Word -> (bad, l1 Word1)
  Word1 -> (l0 Word0, r1 KForward)
  Word0 -> (l0 Header, l1 Word1)
  Header -> (r0 NewCount, r1 SlideK)
  SlideK -> (r0 SlideK2, bad)
  SlideK2 -> (r0 KForward, bad)

  -- Merge one bit into the next rank and shift the suffix left.
  KForward -> (r0 KZero, r1 KForward)
  KZero -> (r1 GrowK, r1 KForward)
  GrowK -> (r1 MoveU, bad)
  MoveU -> (l0 MoveGap, r1 MoveU)
  MoveGap -> (bad, r0 MoveEnd)
  MoveEnd -> (r0 Replace, bad)
  Replace -> (r1 TrimRight, l1 GrowK)
  TrimRight -> (l0 ShortX, r1 TrimRight)
  ShortX -> (bad, l0 BackE)
  BackE -> (l0 BeforeE, l1 BackE)
  BeforeE -> (l0 LeftE, bad)
  LeftE -> (l0 LeftE0, l1 LeftE)
  LeftE0 -> (r0 GoE, l1 LeftE)
  GoE -> (r0 Enter, bad)

  -- Complete the repetition frame.
  NewCount -> (r1 CountGap, bad)
  CountGap -> (r0 Count, bad)
  Count -> (r0 Count0, r1 Count)
  Count0 -> (r0 GoE, r1 Count)

  -- Close the gap one bit at a time.
  Shrink -> (r1 Shift, bad)
  Shift -> (l0 TrimBlock, r1 Shift)
  TrimBlock -> (bad, r0 Forward)
  Forward -> (r0 ShiftNext, bad)
  ShiftNext -> (r1 OverTail, l1 Shrink)
  OverTail -> (l0 TrimX, r1 OverTail)
  TrimX -> (bad, l0 SeekX)
  SeekX -> (l0 SeekGap, l1 SeekX)
  SeekGap -> (l0 SeekU, bad)
  SeekU -> (l0 SeekU0, l1 SeekU)
  SeekU0 -> (l0 Check, l1 SeekU)

  -- Stop at three zeros for another call or two for a return.
  Check -> (l0 Check3, r1 ToFinish)
  Check3 -> (r0 ToShrink, l1 Check1)
  Check1 -> (l0 Check2, r1 NotCount)
  Check2 -> (r0 NotCount0, r1 Again0)
  NotCount0 -> (r0 NotCount, bad)
  NotCount -> (bad, r1 ToShrink)
  ToShrink -> (r0 ToShrink2, bad)
  ToShrink2 -> (r0 Shrink, bad)
  Again0 -> (r0 Again, bad)
  Again -> (bad, r1 AgainGap)
  AgainGap -> (r0 AgainZero, bad)
  AgainZero -> (r0 GoE, bad)
  ToFinish -> (r0 Finish, bad)

  -- The final shift adds two bits to X.
  Finish -> (r1 FinalShift, bad)
  FinalShift -> (l0 FinalTrim, r1 FinalShift)
  FinalTrim -> (bad, r0 FinalForward)
  FinalForward -> (r0 FinalNext, bad)
  FinalNext -> (r1 Plus, l1 Finish)
  p -> (Just (writer !! fromEnum p, R, succ p), bad)
  where
    bad = Nothing
    writer = [True,True,False,False,False] ++ replicate (argument+3) True
      ++ [False,True,False,False] ++ replicate (2*argument) True

groups :: [[Q]]
groups =
  [ [B0,Raise], [FrameL,B1,TrimX], [B2,StartK,LeftV0,Turn3], [B3,AdvanceK,GoV,Turn4]
  , [B4,Returning,Turn5], [B5,High], [B6,CutOld], [B8,Switch], [B9,Turn], [BackRank0,B13]
  , [Level,B14,CrossK,Reboot,SkipW,ToCopy], [AddK,B15,Copy], [B16,OverK], [B17,Erase]
  , [B18,FinalTrim], [B26,MoveGap], [B28,Move11], [B29,Move10], [B30,Take], [Shrink,Enter]
  , [Scan], [Sense], [SlideK,ToFirst], [SlideK2,StepIn], [First,Before], [Drop,Before2]
  , [ToShrink2,Skip,GoE,NotCount], [OverTail,GapL], [Plus4], [FinalNext,Plus2], [Plus]
  , [Back,After], [BeforeX,Word], [LeftV], [Tag], [Bottom], [NextX,Stop,Wait], [NextGap,Pop,GapW]
  , [Gap,Count0,NotCount0,Again,AgainZero], [EraseTest], [Move01], [Take2], [OverX], [Append]
  , [BackCopy], [BackX], [BackRank], [Last], [Complete], [FinalRank], [FinalRank0], [Word1]
  , [Word0], [Header], [KForward], [KZero], [MoveU], [Replace], [TrimRight], [CountGap,ShortX]
  , [BackE], [LeftE], [ToShrink,LeftE0], [Count,Check2,Again0,AgainGap], [Shift], [ShiftNext]
  , [SeekX], [SeekU], [SeekU0], [Check], [Check3], [Check1], [FinalShift], [B7,Turn2]
  , [B10,TrimBlock], [B11], [B12], [B19], [B20], [B21], [B22], [B23], [B24], [B25], [B27]
  , [Back0], [Plus3], [OneMore], [BackGap], [CompleteGap], [GrowK], [MoveEnd], [BeforeE]
  , [NewCount], [Forward], [SeekGap], [ToFinish], [Finish], [FinalForward]
  ]

enter, returning :: Int
enter = Packing.address Halt groups Enter
returning = Packing.address Halt groups Returning

machine :: Machine
machine = Packing.pack Halt filled groups (Switch, True)
  where
    filled q = case row q of
      (a, Nothing) | [q] `elem` groups -> (a, r1 q)
      arms -> arms
