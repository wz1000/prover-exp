module Binary (Bit, Move (..), Edge, Slot, Output (..), Machine (..), assemble) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set qualified as Set

import Compiler

type Bit = Bool
data Move = L | R deriving stock (Eq, Ord, Show)
type Edge = (Bit, Move, Int)
type Slot = (Int, Bit)
data Output = Booping Slot Slot | Halting Slot deriving stock (Eq, Show)
data Machine = Machine
  { table :: [(Edge, Edge)]
  , output :: Output
  }

data Action = Enter Proc | Put Lane Bit | Read Lane | Signal Sound
  deriving stock (Eq, Ord, Show)

type PC = (Proc, [Op])
type Targets = (PC, PC)

data State
  = Finish | Halted
  | Write Action Int | Begin Action | Return Proc
  | Decode Action Bit Int | Across Action Bit | Back Action Bit Bit
  | Forward Lane Bit | End Lane | Backward Lane Bit | Home Lane
  | Cell Lane Move Bit | Skip Int State
  deriving stock (Eq, Ord, Show)

-- A push forgets its bit once the return scan begins.
group :: Action -> Action
group (Put l _) = Put l False
group action = action

site :: PC -> Maybe (Action, Targets)
site (_, []) = Nothing
site (f, op : rest) = case op of
  Call p -> Just (Enter p, both)
  Push l b -> Just (Put l b, both)
  Mark s -> Just (Signal s, both)
  Pop l z o -> Just (Read l, ((f, z ++ rest), (f, o ++ rest)))
  where both = ((f, rest), (f, rest))

tailLoop :: Program -> PC -> Bool
tailLoop prog (p, [Call q]) = p == q && length (prog Map.! p) > 1
tailLoop _ _ = False

-- Only reachable suffixes need addresses.
sites :: Program -> Map Action (Map Targets Int)
sites prog = visit Set.empty Map.empty [(Start, prog Map.! Start)]
  where
    visit _ acc [] = acc
    visit seen acc (pc : todo)
      | Set.member pc seen || tailLoop prog pc = visit seen acc todo
      | otherwise = case site pc of
          Nothing -> visit known acc todo
          Just (action, ts@(zero, one)) ->
            let add m = Map.insertWith (flip const) ts (Map.size m + 1) m
                more = case action of
                  Enter p -> [(p, prog Map.! p)]
                  _ -> []
             in visit known (Map.alter (Just . add . maybe Map.empty id) (group action) acc)
                  (more ++ (zero : one : todo))
      where known = Set.insert pc seen

skip :: Int -> State -> State
skip 0 dest = dest
skip i dest = Skip i dest

assemble :: Program -> Machine
assemble prog = enumerate (begin Start) transition
  where
    book = sites prog
    exits = Map.fromList
      [ ((a, n), ts) | (a, codes) <- Map.toList book, (ts, n) <- Map.toList codes ]
    begin f = pc (f, prog Map.! f)
    -- A single possible return address needs no frame.
    direct f = Map.size (book Map.! Enter f) == 1
    pc (Start, []) = Finish
    pc p@(f, _)
      | tailLoop prog p = begin f
      | otherwise = case site p of
          Nothing | direct f -> pc (fst (exits Map.! (Enter f, 1)))
                  | otherwise -> Return f
          Just (Enter g, _) | direct g -> begin g
          Just (a, ts) -> Write a (book Map.! group a Map.! ts)
    stride = 4
    offset x = fromEnum x + 1
    enter (Put x b) = Forward x b
    enter (Read x) = End x
    enter _ = error "not a stack operation"
    back a b = (False, L, skip (-2) (Back a b False))
    write x dir b = (True, R, skip (offset x - 1) (Cell x dir b))
    home x live = (live, L, skip (1 - stride) (Home x))

    transition :: State -> Bit -> (Bit, Move, State)
    transition s b = case s of
      Finish -> (True, R, if b then Finish else Halted)
      Halted -> error "halt has no outgoing transitions"
      Skip n dest -> (b, if n < 0 then L else R, skip (n - signum n) dest)
      Write a n -> (True, L, if n == 1 then Begin a else Write a (n - 1))
      Begin (Enter f) -> (False, L, begin f)
      Begin a@(Signal _) -> (False, R, Decode a False 0)
      Begin a -> (False, R, Across a False)
      Return f -> (False, R, skip 1 (Decode (Enter f) False 0))
      Decode a bit n
        | b && Map.member (a, n + 1) exits -> (False, R, Decode a bit (n + 1))
        | otherwise ->
            let ts = exits Map.! (a, max 1 n)
             in (False, L, pc ((if bit then snd else fst) ts))
      Across a blank
        | blank && not b -> (False, R, skip stride (enter a))
        | otherwise -> (b, R, Across a (not b))
      Back a bit blank
        | blank && not b -> (False, R, skip 1 (Decode a bit 0))
        | otherwise -> (b, L, Back a bit (not b))
      Forward x carry
        | b || carry -> write x R carry
        | otherwise -> home x False
      End x
        | b -> (True, R, skip (stride - 1) (End x))
        | otherwise -> (False, L, skip (1 - stride) (Backward x False))
      Backward x carry
        | b -> write x L carry
        | otherwise -> back (Read x) carry
      Cell x R carry -> (carry, R, skip (stride - offset x - 1) (Forward x b))
      Cell x L carry -> (carry, L, skip (1 - stride - offset x) (Backward x b))
      Home x
        | b -> home x True
        | otherwise -> back (Put x False) False

enumerate :: State -> (State -> Bit -> (Bit, Move, State)) -> Machine
enumerate initial step = Machine (map row states) output
  where
    output = case Map.lookup Finish ids of
      Just q -> Halting (q, False)
      Nothing -> Booping (mark Beep) (mark Boop)
    order = reachable (Set.singleton initial) (Seq.singleton initial)
    reachable _ Seq.Empty = []
    reachable seen (q Seq.:<| queue) =
      let (!seen', !queue') = foldl' discover (seen, queue) [step q False, step q True]
       in q : reachable seen' queue'
    discover (seen, queue) (_, _, dest)
      | dest == Halted || Set.member dest seen = (seen, queue)
      | otherwise = (Set.insert dest seen, queue Seq.|> dest)

    -- A frame starts on blank and its decoder starts on one.
    pairs = zip [q | q@Write{} <- order] [q | q@(Decode _ _ 0) <- order]
    onOne = Map.fromList pairs
    share = Map.fromList [(d, w) | (w, d) <- pairs]
    states = filter (\q -> Map.notMember q share) order
    ids = Map.fromList (zip states [0 ..])
    index Halted = -1
    index q = ids Map.! Map.findWithDefault q q share
    row q = (edge (step q False), edge (step (Map.findWithDefault q q onOne) True))
    edge (b, dir, dest) = (b, dir, index dest)
    mark sound = (index (Begin (Signal sound)), False)
