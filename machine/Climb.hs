module Climb (climb, enter, returning) where

import Binary
import Data.List (nub)
import Data.Map.Strict qualified as Map

data Q
  = Seek | Rank | More | Down | Drop | RightRank
  | Base | Plus | Plus2 | Back | LeftRank | Frame
  | Push | Split | Across | Extend | Copy | Skip | Append | Rewind | Resume | Restart
  | Top | Count | Dec1 | Dec2 | Dec3 | Shift | Shrink | Trim
  | Last1 | Last2 | Last3 | Last4 | Last5 | Reduce | Clear | StopAtEnd
  | Below | Stop | Wipe1 | Wipe2 | Wipe3 | Wipe4 | Erase
  | CompleteRank | Take | Move | Pass | Over | Extra | Add | Ret | Cross | Next
  | Mark | Mark1 | Mark2 | Mark3
  | SkipTag | SkipGap | Consume | Slide | Slide1 | Slide2 | Sweep | Remove | Forward
  | Finish | Finish1 | Finish2 | Finish3 | Finish4 | Finish5 | Finish6
  | CopyRank | ReadRank | ShiftRank | Jump | OverRank | AddRank | BackRank | RewindRank | SeekRank | ReturnRank
  deriving stock (Enum, Bounded, Eq, Ord)

seed :: [Bit]
seed = [True,False,False,True,False] ++ replicate 5 True ++ [False] ++ replicate 4 True

index :: Q -> Int
index q = addresses Map.! q
  where
    addresses = Map.fromList [(p, i) | (i, group) <- zip [0..] groups, p <- group]

-- A shared read must write, move and branch to the same physical state.
groups :: [[Q]]
groups = shared ++ [[q] | q <- [minBound .. maxBound], q `notElem` concat shared]
  where
    shared =
      [ [Dec1], [Forward], [Last1, Wipe2, Jump], [Wipe3], [Down], [Drop]
      , [Dec2], [Shrink], [Push, Restart], [Split], [Sweep], [Remove]
      , [Trim], [Next], [Add]
      , [Last2, SkipGap], [Count, Wipe1, SkipTag], [Take, Finish]
      , [Over, Finish5], [Extra, Finish6], [Seek, Ret], [Rank, Cross]
      , [Mark, Finish1], [Mark3, Finish3], [Finish4, CopyRank]
      , [Last5, Plus2], [Reduce, Dec3], [StopAtEnd, Last3]
      , [Mark1, Wipe4], [Mark2, Move], [Slide1, Pass]
      ]

enter, returning :: Int
enter = index Rank
returning = index LeftRank

l0, l1, r0, r1 :: Q -> Maybe Edge
l0 q = Just (False, L, index q)
l1 q = Just (True, L, index q)
r0 q = Just (False, R, index q)
r1 q = Just (True, R, index q)

-- Rank enters on the last of rank + 1 ones, before 0 and the argument.
row :: Q -> (Maybe Edge, Maybe Edge)
row q = case q of
  Seek -> (l0 Rank, l1 Seek)
  Rank -> (bad, l1 More)
  More -> (r0 Base, l1 Down)
  Down -> (r0 Drop, l1 Down)
  Drop -> (bad, r0 RightRank)
  RightRank -> (l0 Rank, r1 RightRank)
  Base -> (r0 Plus, r1 Base)
  Plus -> (r1 Plus2, r1 Plus)
  Plus2 -> (l1 Back, bad)
  Back -> (l0 LeftRank, l1 Back)
  LeftRank -> (l0 Frame, l1 LeftRank)

  -- An empty frame becomes a repetition count by moving the rank right.
  Frame -> (r0 Push, l1 Top)
  Push -> (r1 Split, bad)
  Split -> (bad, r0 Across)
  Across -> (r1 Extend, r1 Across)
  Extend -> (l0 Rank, r0 Copy)
  Copy -> (r0 Append, r1 Copy)
  Append -> (l1 Rewind, r1 Append)
  Rewind -> (l0 Resume, l1 Rewind)
  Resume -> (l0 Restart, l1 Resume)
  Restart -> (r1 Split, l1 Restart)

  -- A run of r + 1 ones requests r calls. The last one adds a successor.
  Top -> (l0 Below, l1 Count)
  Count -> (r0 Last1, r1 Dec1)
  Dec1 -> (bad, r1 Dec2)
  Dec2 -> (bad, r0 Dec3)
  Dec3 -> (r1 Shift, bad)
  Shift -> (l1 Shrink, r1 Shift)
  Shrink -> (bad, r0 Trim)
  Trim -> (bad, r1 Skip)
  Skip -> (l0 Next, r1 Skip)
  Next -> (bad, l0 Seek)
  Last1 -> (bad, r1 Last2)
  Last2 -> (bad, r1 Last3)
  Last3 -> (r1 Last4, bad)
  Last4 -> (l1 Last5, r1 Last4)
  Last5 -> (bad, l1 Reduce)
  Reduce -> (bad, r0 Clear)
  Clear -> (l0 StopAtEnd, r1 Clear)
  StopAtEnd -> (bad, l0 Back)

  -- The first result supplies the number of further diagonal calls.
  Below -> (l0 Stop, r1 SkipTag)
  Stop -> (Just (True, R, -1), r0 Wipe1)
  Wipe1 -> (r0 Wipe2, bad)
  Wipe2 -> (r0 Wipe3, bad)
  Wipe3 -> (bad, r0 Wipe4)
  Wipe4 -> (r0 Erase, bad)
  Erase -> (r0 Take, r0 Erase)
  Take -> (l0 Mark, l0 Move)
  Move -> (r1 Pass, bad)
  Pass -> (r0 Over, bad)
  Over -> (r0 Extra, r1 Over)
  Extra -> (r0 Add, bad)
  Add -> (l1 Ret, r1 Add)
  Ret -> (l0 Cross, l1 Ret)
  Cross -> (l0 ReturnRank, bad)
  Mark -> (l1 Mark1, bad)
  Mark1 -> (bad, r0 Mark2)
  Mark2 -> (bad, r1 Mark3)
  Mark3 -> (r0 CopyRank, bad)

  -- Slide the outer count right through the old rank, dropping one call.
  SkipTag -> (r0 Jump, bad)
  Jump -> (bad, r1 SkipGap)
  SkipGap -> (r0 Consume, bad)
  Consume -> (l0 Finish, l0 Slide)
  Slide -> (l1 Slide1, bad)
  Slide1 -> (bad, l0 Slide2)
  Slide2 -> (l1 Sweep, bad)
  Sweep -> (r0 Remove, l1 Sweep)
  Remove -> (bad, r0 Forward)
  Forward -> (r0 Jump, r1 Forward)
  Finish -> (l0 Finish1, bad)
  Finish1 -> (bad, l1 Finish2)
  Finish2 -> (l0 Finish3, bad)
  Finish3 -> (r0 Finish4, l1 Finish3)
  Finish4 -> (bad, r0 Finish5)
  Finish5 -> (r0 Finish6, r1 Finish5)
  Finish6 -> (bad, r1 Mark3)

  -- Duplicate the argument as the next rank.
  CopyRank -> (r0 ReadRank, bad)
  ReadRank -> (l0 CompleteRank, l0 ShiftRank)
  CompleteRank -> (r1 Seek, bad)
  ShiftRank -> (r1 OverRank, bad)
  OverRank -> (r0 AddRank, bad)
  AddRank -> (r0 BackRank, r1 AddRank)
  BackRank -> (l1 RewindRank, r1 BackRank)
  RewindRank -> (l0 SeekRank, l1 RewindRank)
  SeekRank -> (r0 ReadRank, l1 SeekRank)
  ReturnRank -> (r0 Take, l1 ReturnRank)
  where bad = Nothing

climb :: Machine
climb = Machine (zipWith build [0..] groups) (Halting (index Stop, False))
  where
    build i group = (choose (writer i ++ map fst rows), choose (map snd rows))
      where
        rows = map row group
        choose edges = case nub [e | Just e <- edges] of
          [] -> (False, R, i)
          [e] -> e
          _ -> error "incompatible climb phases"
    writer i = case drop i seed of
      [] -> []
      [_] -> [l1 Seek]
      bit : _ -> [Just (bit, R, i + 1)]
