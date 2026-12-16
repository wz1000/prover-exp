module Matrix (machine, enter, startPass) where

import Data.List (nub, sort)
import Data.Map.Strict qualified as Map

import Binary

data Q
  = Boot | B2 | B3 | B4 | B5 | B6 | B7 | B8 | B9 | B10 | B11 | Init | Ig | Ig2 | Is2
  | PStart | PNext | PFind | PFirst | PTake | PPrep | PBack | PWhich | PIf | P3 | P4
  | FuelHere | NoP | Regular | MoreFuel | RegularX | Twos | R7 | R6 | R5 | R4 | R3 | R2
  | R1 | XLast | RunLeft | RunCheck | ReturnTop | HeadLeft | HeadCheck | HeadMore
  | NextField | SkipTwo | SkipThird | Tip | HRet | HMore | HStart | HCheckIn | HFind
  | HTake | HW | HGap | HWest | HPeek | HPut | HGo | HCheck | HRight | HRestore | HSkip
  | HBack | HGap2 | HLeft | HChk | HZero | HS | HDivider | F1 | C6 | F2 | FindEnd | N5
  | LocateActive | HoldLast | RealSource | N6 | LocateActiveTest | MakeSeam | AtomBack | D2
  | FirstErase | WipeEven | FinishCopy | D3 | LengthTest | WipeOdd | PastSep | D4
  | RestoreTip | EraseAtom | FuseA | D5 | F5 | FailEnd | D6 | F6 | Parity0 | D7 | F7
  | SkipKEnd | Parity1 | RestoreSpan | D8 | F8 | J3 | StampCross | D1 | TickGap | WsOne
  | MarginWest1 | TickA | WsZero | NewA | TentativeB | TakeAmount | TickAfter | AmountRem
  | UndoB | AdvancedTest | SeedA | GapRun | UndoA | KScan | E6 | StartB | NextT | KHold
  | E7 | TerminalT | E8 | TerminalLast | E9 | E10 | EndKind | KCross | SelectedEnd
  | SelectedSep | SelectedCross | ExteriorBlank | SourceOrBoot | HomeMode | CreateSecond
  | CreateThird | PadBack | PadFirst | Tail | Join | AtField | Four | Three | Two | One
  | AfterOne | AfterTwo | AfterThree | CheckMore | NextOrEnd | Ended | Drain | JoinGap
  | Budget | Fuel | Fuel2 | Fuel3 | Fuel4 | EraseLast | DecPhase | MoveBack | HomeW
  deriving stock (Enum, Bounded, Eq, Ord)

groups :: [[Q]]
groups =
  [ [R3, Boot], [B2, RealSource, SelectedEnd], [R2, B8], [B3, TickAfter, AtomBack]
  , [SelectedSep, SeedA], [Fuel, B9], [R1], [B4, UndoB, FirstErase], [AdvancedTest]
  , [NextField, StartB], [SelectedCross], [B10, TentativeB, CreateThird], [Fuel2]
  , [RunLeft], [HeadLeft, XLast], [B5, UndoA], [LengthTest], [KScan], [E6], [B6, TerminalT]
  , [HeadMore, HomeMode, SkipTwo], [Ig, LocateActive, Init], [Four, B11, PadBack]
  , [DecPhase, Ended], [Fuel3], [RunCheck, ExteriorBlank], [HeadCheck], [KHold, RestoreTip]
  , [EraseAtom], [E7], [B7, TerminalLast], [R6, Is2], [FinishCopy, SkipThird]
  , [Ig2, LocateActiveTest], [Three, PadFirst], [Drain], [MoveBack, RegularX], [Fuel4]
  , [ReturnTop, WipeEven], [N5], [F5], [E8], [F1], [PStart], [R5, PWhich]
  , [SkipKEnd, PastSep], [Tip], [D4], [NextOrEnd, Two], [HomeW], [EraseLast], [WipeOdd]
  , [N6], [F6], [E9], [F2], [PNext], [PIf], [R4, NoP], [FuseA], [J3, RestoreSpan], [Tail]
  , [HRet], [D5], [Join, One], [F7], [E10], [SourceOrBoot, EndKind], [PFind], [P3]
  , [MoreFuel], [NextT, FailEnd], [WsOne, StampCross], [JoinGap], [AtField]
  , [HDivider, HMore], [D6], [CheckMore, AfterOne, AfterTwo, AfterThree], [F8, D2]
  , [KCross], [PFirst, HPut], [P4], [Parity0], [WsZero, MarginWest1], [Budget], [HStart]
  , [C6], [D7], [TickGap, D3], [HGo], [PTake], [Twos], [Parity1], [TakeAmount, NewA]
  , [HCheckIn], [FindEnd], [D8], [TickA, CreateSecond], [HCheck], [FuelHere, HoldLast]
  , [PPrep], [R7, HZero], [AmountRem], [HFind], [D1], [HRight], [Regular, MakeSeam], [HW]
  , [HS], [GapRun], [HSkip], [HRestore], [PBack], [HGap], [HTake], [HWest], [HBack]
  , [HPeek], [HGap2], [HLeft], [HChk]
  ]

index :: Q -> Int
index q = addresses Map.! q
  where
    addresses = Map.fromList [(p, i) | (i, group) <- zip [0..] groups, p <- group]

enter, startPass :: Int
enter = index NextField
startPass = index Init

-- Mirror the logical tape so the first instruction is 1R1.
l0, l1, r0, r1 :: Q -> Maybe Edge
l0 q = Just (False, R, index q)
l1 q = Just (True, R, index q)
r0 q = Just (False, L, index q)
r1 q = Just (True, L, index q)

row :: Q -> (Maybe Edge, Maybe Edge)
row q = case q of
  -- Blank tape
  Boot -> (l1 B2, bad)
  B2 -> (l1 B3, bad)
  B3 -> (l0 B4, bad)
  B4 -> (l1 B5, bad)
  B5 -> (l1 B6, bad)
  B6 -> (l1 B7, bad)
  B7 -> (l1 B8, bad)
  B8 -> (l1 B9, bad)
  B9 -> (l1 B10, bad)
  B10 -> (l1 B11, bad)
  B11 -> (l1 Ig, bad)

  -- Start a pass or replenish the repetition count
  Init -> (bad, l1 Ig)
  Ig -> (l0 Ig2, bad)
  Ig2 -> (l0 HeadMore, bad)
  Is2 -> (r1 PStart, bad)
  PStart -> (r0 PNext, r1 PStart)
  PNext -> (r0 PFind, r1 PStart)
  PFind -> (r0 PFind, r1 PFirst)
  PFirst -> (bad, r0 PTake)
  PTake -> (r0 FuelHere, l0 PPrep)
  PPrep -> (l0 HW, l0 HW)
  PBack -> (l0 PWhich, l1 PBack)
  PWhich -> (l0 PIf, bad)
  PIf -> (l0 P3, r0 PFind)
  P3 -> (l0 P4, r0 PFind)
  P4 -> (l0 Twos, r0 PFind)
  FuelHere -> (l0 NoP, l1 Regular)
  NoP -> (l0 MoreFuel, bad)
  Regular -> (l0 PBack, bad)
  MoreFuel -> (l1 RegularX, l1 MoreFuel)
  RegularX -> (l0 HomeW, bad)

  -- Consume the counter from the right, printing fields on the left
  Twos -> (l0 Twos, l0 R7)
  R7 -> (bad, l0 R6)
  R6 -> (bad, l0 R5)
  R5 -> (bad, l0 R4)
  R4 -> (bad, l0 R3)
  R3 -> (bad, l0 R2)
  R2 -> (bad, l0 R1)
  R1 -> (l0 RunLeft, l0 XLast)
  XLast -> (bad, l1 HeadLeft)
  RunLeft -> (l0 RunCheck, l1 RunLeft)
  RunCheck -> (r0 ReturnTop, l1 RunLeft)
  ReturnTop -> (r0 NextField, bad)
  HeadLeft -> (l0 HeadCheck, l1 HeadLeft)
  HeadCheck -> (l1 HeadMore, l1 HeadLeft)
  HeadMore -> (l1 Is2, bad)

  -- Inspect the fourth bit
  NextField -> (bad, r1 SkipTwo)
  SkipTwo -> (bad, r1 SkipThird)
  SkipThird -> (bad, r1 Tip)
  Tip -> (r1 Tail, l0 HRet)
  HRet -> (l1 HMore, l1 HRet)
  HMore -> (r1 HStart, bad)
  HStart -> (r0 HCheckIn, r1 HStart)
  HCheckIn -> (r0 HFind, r1 HStart)
  HFind -> (r0 HFind, r1 HSkip)
  HTake -> (l0 HBack, l0 HW)

  -- A one-cell hole advances by two, a two-cell hole by one
  HW -> (l0 HGap, l1 HW)
  HGap -> (l0 HGap, l1 HWest)
  HWest -> (l0 HPeek, l1 HWest)
  HPeek -> (r0 HPut, l1 HWest)
  HPut -> (r1 HGo, bad)
  HGo -> (r0 HCheck, r1 HGo)
  HCheck -> (r0 HRight, r1 HGo)
  HRight -> (r0 HRight, r1 HRestore)
  HRestore -> (r1 HSkip, r1 HRestore)
  HSkip -> (r1 PTake, r1 HTake)
  HBack -> (l0 HGap2, l1 HBack)
  HGap2 -> (l0 HGap2, l1 HLeft)
  HLeft -> (l0 HChk, l1 HLeft)
  HChk -> (r0 HZero, l1 HLeft)
  HZero -> (r0 HS, bad)
  HS -> (r0 HDivider, r1 HS)
  HDivider -> (bad, r0 C6)

  -- Positive cut, adapted from hzyhhzy, bb68/kernel.txt (see MATRIX-MACHINE.md)
  F1 -> (r0 F2, r1 F1)
  C6 -> (r0 FindEnd, r1 C6)
  F2 -> (r0 SourceOrBoot, r1 F1)
  FindEnd -> (l0 HoldLast, r1 FindEnd)
  N5 -> (l0 N6, l1 N5)
  LocateActive -> (l0 LocateActiveTest, l1 LocateActive)
  HoldLast -> (bad, l1 MakeSeam)
  RealSource -> (l1 AtomBack, bad)
  N6 -> (r0 ExteriorBlank, l1 N5)
  LocateActiveTest -> (l0 HomeMode, l1 LocateActive)
  MakeSeam -> (bad, r0 D2)
  AtomBack -> (l0 FirstErase, bad)
  D2 -> (r0 D3, r1 D2)
  FirstErase -> (bad, l0 LengthTest)
  WipeEven -> (r0 NextField, r0 WipeOdd)
  FinishCopy -> (r0 PastSep, bad)
  D3 -> (r0 CreateSecond, l0 D4)
  LengthTest -> (r1 RestoreTip, l0 EraseAtom)
  WipeOdd -> (r0 WipeEven, r0 WipeEven)
  PastSep -> (r0 FuseA, bad)
  D4 -> (l0 D5, l1 D4)
  RestoreTip -> (l1 N5, bad)
  EraseAtom -> (l0 F5, l0 EraseAtom)
  FuseA -> (r1 FailEnd, r1 FuseA)
  D5 -> (r0 D6, l1 D4)
  F5 -> (l0 F6, l1 F5)
  FailEnd -> (r0 Parity0, r1 FailEnd)
  D6 -> (r0 D6, r0 D7)
  F6 -> (l0 F7, l1 F5)
  Parity0 -> (l0 SkipKEnd, r1 Parity1)
  D7 -> (l0 RestoreSpan, r1 D8)
  F7 -> (r1 F8, l1 F7)
  SkipKEnd -> (bad, l1 J3)
  Parity1 -> (l1 J3, r1 Parity0)
  RestoreSpan -> (l1 RestoreSpan, l0 StampCross)
  D8 -> (r0 D1, r1 D8)
  F8 -> (r0 TickGap, r1 F8)
  J3 -> (bad, l0 WsOne)
  StampCross -> (l1 MarginWest1, l1 StampCross)
  D1 -> (r1 D2, r1 D8)
  TickGap -> (r0 TickA, bad)
  WsOne -> (l1 WsZero, l1 WsOne)
  MarginWest1 -> (l0 NewA, bad)
  TickA -> (r1 TentativeB, r1 TickA)
  WsZero -> (l0 TakeAmount, l0 WsOne)
  NewA -> (r1 F1, bad)
  TentativeB -> (bad, r0 TickAfter)
  TakeAmount -> (bad, l0 AmountRem)
  TickAfter -> (l0 UndoB, r1 AdvancedTest)
  AmountRem -> (r0 SeedA, r1 GapRun)
  UndoB -> (l1 UndoA, bad)
  AdvancedTest -> (r0 KScan, r1 E6)
  SeedA -> (r1 StartB, bad)
  GapRun -> (r0 GapRun, r1 NextT)
  UndoA -> (bad, r0 E6)
  KScan -> (l0 KHold, r1 KScan)
  E6 -> (r0 E7, r1 E6)
  StartB -> (r0 TerminalT, bad)
  NextT -> (r0 Parity0, r1 NextT)
  KHold -> (bad, l1 EraseAtom)
  E7 -> (r0 E8, r1 E6)
  TerminalT -> (l1 TerminalLast, r1 TerminalT)
  E8 -> (r1 E9, r1 E8)
  TerminalLast -> (bad, r0 F1)
  E9 -> (l0 E10, r1 EndKind)
  E10 -> (l0 F5, l1 E10)
  EndKind -> (l0 KCross, l1 SelectedEnd)
  KCross -> (r1 E6, l1 KCross)
  SelectedEnd -> (bad, l1 SelectedSep)
  SelectedSep -> (bad, l0 SelectedCross)
  SelectedCross -> (l0 LocateActive, l1 SelectedCross)
  ExteriorBlank -> (r0 WipeEven, bad)
  SourceOrBoot -> (bad, l1 RealSource)
  HomeMode -> (bad, r1 FinishCopy)
  CreateSecond -> (r1 CreateThird, bad)
  CreateThird -> (l1 PadBack, bad)
  PadBack -> (bad, l1 PadFirst)
  PadFirst -> (l0 D4, bad)

  -- Shift each separator four cells to the left
  Tail -> (r1 JoinGap, r1 AtField)
  Join -> (r1 AtField, bad)
  AtField -> (l0 Four, r1 AtField)
  Four -> (bad, l1 Three)
  Three -> (bad, l1 Two)
  Two -> (bad, l1 One)
  One -> (bad, r0 AfterOne)
  AfterOne -> (bad, r1 AfterTwo)
  AfterTwo -> (bad, r1 AfterThree)
  AfterThree -> (bad, r1 CheckMore)
  CheckMore -> (r0 NextOrEnd, bad)
  NextOrEnd -> (l0 Ended, l1 Join)
  Ended -> (l0 Drain, bad)
  Drain -> (l0 RunLeft, l0 Drain)

  -- Convert the final gap into the next width and consume a return
  JoinGap -> (r1 JoinGap, r1 Budget)
  Budget -> (r0 Fuel, r1 Budget)
  Fuel -> (bad, r1 Fuel2)
  Fuel2 -> (l0 DecPhase, r1 Fuel3)
  Fuel3 -> (l0 DecPhase, r1 Fuel4)
  Fuel4 -> (Just (True, R, -1), r1 EraseLast)
  EraseLast -> (l0 DecPhase, r1 EraseLast)
  DecPhase -> (bad, l0 MoveBack)
  MoveBack -> (l0 HomeW, l1 MoveBack)
  HomeW -> (r0 Init, l1 HomeW)
  where bad = Nothing

machine :: Machine
machine
  | sort (concat groups) /= [minBound .. maxBound] = error "invalid matrix packing"
  | otherwise = Machine (map build groups) (Halting (index Fuel4, False))
  where
    build group = (choose (map fst rows), choose (map snd rows))
      where rows = map row group
    choose arms = case nub [e | Just e <- arms] of
      [e] -> e
      [] -> error "unused matrix arm"
      _ -> error "incompatible matrix phases"
