module MachineSpec (tests) where

import Control.Monad (forM, forM_, when)
import Data.Bits (testBit)
import Data.Either (isLeft)
import Data.IntSet qualified as Set
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase, (@?=))

import Binary
import Climb qualified
import ClockSpec qualified
import Compiler
import HistorySpec qualified
import Kernel.Code
import Kernel.Eval
import Kernel.Tree
import MatrixSpec qualified
import Regrowth (regrowth, scanState)
import Replay
import Script.Load (Loaded (..), loadSource)
import Script.Run (Context (..))

compileMachine :: Text -> Text -> IO Machine
compileMachine src name =
  either (assertFailure . Text.unpack) (pure . assemble) (parseStream "source" src name)

compileOnce :: Text -> Text -> IO Machine
compileOnce src name =
  either (assertFailure . Text.unpack) (pure . assemble) (parseMachine Once "source" src name)

asPX :: Text -> Text -> [Int] -> Assertion
asPX src name expected = do
  let check = either (assertFailure . Text.unpack) pure
  loaded <- check (loadSource 10000000 "source" src)
  let f = loaded.context.globals Map.! name
      size (_ :. xs) = 1 + size xs
      size _ = 0
  actual <- forM [0 .. length expected - 1] $ \i -> do
    let input = list (replicate i Nil)
    case eval 10000000 Nil (CApp (CQuote f) (CQuote input)) of
      Right (tree, _) -> pure (size tree)
      Left reason -> assertFailure (show reason)
  actual @?= expected
  machine <- compileMachine src name
  fmap (map snd) (replay 600000000 (length expected) machine) @?= Right expected

amplifier :: IO Text
amplifier = Text.readFile "examples/Shared/BusyBeaver/amplifier.px"

-- Instruction 8 halts. State 2 is its silent sink.
guest :: [Int] -> Tree
guest table = path 0 :. ((row 0 :. row 1) :. (row 2 :. row 3))
  where
    bit True = list [Nil]
    bit False = Nil
    path :: Int -> Tree
    path i = list [bit (testBit i 1), bit (testBit i 0)]
    row i = rule (2 * i) :. rule (2 * i + 1)
    rule i =
      let k = if i < 4 then table !! i else 8
       in bit (i == 0 || i == 3) :. bit (testBit k 0) :. bit (testBit k 1) :. path (k `div` 4)

ringAt :: Int -> [Int] -> Bool
ringAt n table = walk n 0 0 Set.empty
  where
    walk _ 2 _ _ = False
    walk k state x ones =
      let i = 2 * state + fromEnum (Set.member x ones)
          rule = table !! i
          tape = (if odd rule then Set.insert else Set.delete) x ones
          to = if testBit rule 1 then x - 1 else x + 1
       in if k == 0 then i == 0 || i == 3 else walk (k - 1) (rule `div` 4) to tape

checkGuests :: Assertion
checkGuests = do
  src <- amplifier
  loaded <- either (assertFailure . Text.unpack) pure (loadSource 10000000 "source" src)
  let ring = CQuote (loaded.context.globals Map.! "rings")
  forM_ (sequence (replicate 4 [0 .. 8])) $ \table -> do
    let f = CApp ring (CQuote (guest table))
    forM_ [0 .. 7] $ \fuel -> do
      let actual = eval 50000 Nil (CApp f (CQuote (list (replicate fuel Nil))))
      fmap ((/= Nil) . fst) actual @?= Right (ringAt fuel table)

consistency :: IO Text
consistency = Text.readFile "examples/Shared/BusyBeaver/consistency.px"

loadFunctions :: Text -> IO (Text -> [Tree] -> IO Tree)
loadFunctions src = do
  loaded <- either (assertFailure . Text.unpack) pure (loadSource 10000000 "source" src)
  pure $ \name args -> do
    let f = loaded.context.globals Map.! name
    case eval 10000000 Nil (foldl' CApp (CQuote f) (map CQuote args)) of
      Right (tree, _) -> pure tree
      Left reason -> assertFailure (show reason)

checkProofs :: Assertion
checkProofs = do
  run <- consistency >>= loadFunctions
  let i = list [Nil]
      j = list [i]
      k = list [j]
      mem v w = Nil :. v :. w
      imp p q = i :. p :. q
      allOf v p = j :. v :. p
      top = imp Nil Nil
      atom = mem Nil i
      quantified = allOf i atom
      ax tag args = Nil :. tag :. args
      check d result = run "conclude" [d] >>= (@?= result)
      axiomK = ax Nil (top :. atom)
  check axiomK (imp top (imp atom top))
  check (i :. j :. axiomK) (allOf j (imp top (imp atom top)))
  check (j :. axiomK :. Nil) (imp atom top)
  check (j :. axiomK :. axiomK) top
  check (ax k (atom :. Nil :. j)) (imp (allOf Nil atom) (mem j i))
  check (ax k (quantified :. Nil :. i)) top
  run "rename" [Nil, i, Nil, allOf Nil atom] >>= (@?= list [allOf Nil atom])
  run "absent" [Nil, quantified] >>= (@?= Nil)
  run "absent" [i, quantified] >>= (@?= list [quantified])
  let four = list [k]
      five = list [four]
      six = list [five]
  check (ax four (atom :. Nil :. top)) top
  check (ax five (mem four i :. Nil)) top
  check (ax six (mem j i :. Nil)) top
  check (ax six (allOf j atom :. Nil)) top
  forM_ [Nil, i, j, k, four, five, six] $ \tag -> do
    f <- run "fixed" [tag]
    run "formula" [f] >>= (@?= f)
    assertBool "degenerate set axiom" (f /= top && f /= Nil)

checkCounter :: Assertion
checkCounter = do
  run <- consistency >>= loadFunctions
  let bits :: Int -> Tree
      bits 0 = Nil
      bits n = (if odd n then list [Nil] else Nil) :. bits (n `div` 2)
      encode (l :. r) = list [Nil] : encode l ++ encode r
      encode _ = [Nil]
      trees :: Int -> [Tree]
      trees 0 = [Nil]
      trees n = let ts = trees (n - 1) in Nil : [l :. r | l <- ts, r <- ts]
  forM_ [0 .. 511] $ \n -> do
    run "advance" [bits n] >>= (@?= bits (n + 1))
    d <- run "readTree" [bits n]
    t <- run "fst" [d]
    f <- run "conclude" [t]
    assertBool "unexpected contradiction" (f /= Nil)
  forM_ (trees 3) $ \t -> do
    let padded = list (reverse (dropWhile (== Nil) (reverse (encode t))))
    run "readTree" [padded] >>= (@?= (t :. Nil))

checkRegrowth :: Assertion
checkRegrowth = do
  (length regrowth.table, regrowth.output) @?= (98, Halting (31, False))
  edges Map.! (0, False) @?= (True, R, 1)
  [(q, b) | ((q, b), (_, _, d)) <- Map.toList edges, d == -1] @?= [(31, False)]
  assertBool "bad target" (all (\(_, _, d) -> -1 <= d && d < 98) (Map.elems edges))
  check (0, 0, Set.empty) (replicate 4 '(' ++ replicate 4 ')') 4 True
  let small = (scanState, 0, tape "(())" 2 True)
      (_, before, _) = walk False 10597 False small
      (_, after, ones) = walk False 10598 False small
  assertBool "premature halt" (before /= -1)
  (after, Set.size ones) @?= (-1, 39)
  forM_ [1 .. 5] $ \size -> forM_ (forests size) $ \p ->
    forM_ [0 .. 5] $ \n -> forM_ [False, True] $ \phase ->
      check (scanState, 0, tape p n phase) (cut p n) (n + 1) phase
  forM_ [0 .. 40] $ \n -> do
    let h = 1 + (n + 1) `div` 2
    check (scanState, 0, tape "" n True) (replicate h '(' ++ replicate h ')') 0 False
    let (_, q, _) = walk True 20 False (scanState, 0, tape "" n False)
    q @?= -1
  where
    edges = Map.fromList [((q, b), e) | (q, (z, o)) <- zip [0 ..] regrowth.table,
                                       (b, e) <- [(False, z), (True, o)]]
    tape p n phase = Set.fromList [i | (i, True) <- zip [0 ..] bits]
      where bits = concat [[c == '(', True] | c <- p ++ ")"] ++ [phase, False] ++ replicate n True
    walk :: Bool -> Int -> Bool -> (Int, Int, Set.IntSet) -> (Int, Int, Set.IntSet)
    walk boundary fuel left (q, x, t)
      | q == -1 || (boundary && left && q == scanState) || fuel == 0 = (x, q, t)
      | otherwise =
          let (b, d, next) = edges Map.! (q, Set.member x t)
              changed = (if b then Set.insert else Set.delete) x t
          in walk boundary (fuel - 1) (left || q /= scanState)
               (next, if d == R then x - 1 else x + 1, changed)
    check start p n phase = do
      let (x, q, t) = walk True 100000 False start
          origin = Set.findMin t - if null p then 1 else 0
      q @?= scanState
      assertBool "entry in leading opens" (x == origin || (x == origin + 1 && not (null p)))
      Set.map (subtract origin) t @?= tape p n phase
    forests :: Int -> [String]
    forests 0 = [""]
    forests n = ['(' : a ++ ")" ++ b | i <- [0 .. n - 1], a <- forests i, b <- forests (n - 1 - i)]
    cut ('(' : ')' : rest) _ = rest
    cut p n = replicate (depth - 2) '(' ++ concat (replicate (n + 1) ('(' : body)) ++ rest
      where
        depth = length (takeWhile (== '(') p)
        suffix = drop (depth + 1) p
        balances = scanl (\d c -> if c == '(' then d + 1 else d - 1) (1 :: Int) suffix
        (body, rest) = splitAt (length (takeWhile (> 0) balances)) suffix

checkClimb :: Assertion
checkClimb = do
  (length m.table, m.output) @?= (65, Halting (50, False))
  step 0 False @?= (True, R, 1)
  [q | (q, (z, o)) <- zip [0..] m.table, (_, _, d) <- [z, o], d < 0] @?= [50 :: Int]
  assertBool "bad climb target" $
    and [-1 <= d && d < 65 | (z, o) <- m.table, (_, _, d) <- [z, o]]
  check 19 (0, 0, Set.empty) (entering, fresh, 4, 4)
  px <- Text.readFile "examples/Shared/BusyBeaver/erased.px" >>= loadFunctions
  forM_ [0, 1] $ \k -> forM_ [0..8] $ \n ->
    px "coreCalls" [numeral k, numeral 1, numeral n] >>= complete (entering, outer 0, k, n)
  px "coreRounds" [numeral 1, numeral 1] >>= complete (done, outer 1, 3, 1)
  forM_ [0..5] $ \k -> forM_ [0..8] $ \n -> do
    forM_ [fresh, outer 0, outer 3 ++ "0110"] $ \frames -> do
      let call = (entering, frames, k, n)
      if k == 0
        then check (2*n+8) (tape call) (done, frames, 0, n+2)
        else check (2*k+4) (tape call) (entering, frames ++ "0", k-1, n)
      forM_ [1..5] $ \r -> do
        let pending = (done, frames ++ "0" ++ ones (r+1), k, n)
        if r == 1
          then check (2*k+2*n+18) (tape pending) (done, frames, k+1, n+1)
          else check (2*k+2*n+15) (tape pending) (entering, frames ++ "0" ++ ones r, k, n)
      when (n > 0) $
        check (2*n*n+7*n+7+2*k*(n+1)) (tape (done, frames ++ "0", k, n))
          (entering, frames ++ "0" ++ ones (n+1), k, n)
    when (n > 0) $ do
      check (4*n*n+12*n+21+2*k) (tape (done, fresh, k, n)) (entering, outer (n-1), n, n)
      forM_ [1..6] $ \r ->
        check (2*n*n+5*n+(2*r+10)*k+4*r+29) (tape (done, outer r, k, n))
          (entering, outer (r-1), n, n)
    let (steps, (end, _, cells)) = run False 100 (tape (done, outer 0, k, n))
        (_, _, expected) = tape (done, fresh, k, n)
    (steps, end, cells) @?= (k+6, -1, expected)
  where
    m = Climb.climb
    entering = Climb.enter
    done = Climb.returning
    fresh = "1001"
    ones n = replicate n '1'
    outer n = ones n ++ "01"
    step q b = (if b then snd else fst) (m.table !! q)
    tape :: (Int, String, Int, Int) -> (Int, Int, Set.IntSet)
    tape (q, frames, k, n) = (q, 0, Set.fromList [i | (i, '1') <- zip [-length prefix..] bits])
      where
        prefix = frames ++ "0" ++ ones k
        bits = prefix ++ "10" ++ ones n
    run :: Bool -> Int -> (Int, Int, Set.IntSet) -> (Int, (Int, Int, Set.IntSet))
    run boundary limit = go 0
      where
        go !steps t@(q, x, cells)
          | q == -1 || steps == limit = (steps, t)
          | otherwise =
              let (b, d, next) = step q (Set.member x cells)
                  cells' = (if b then Set.insert else Set.delete) x cells
                  x' = if d == R then x+1 else x-1
                  t' = (next, x', cells')
                  call = next == entering && Set.member x' cells'
              in if boundary && (call || next == done) && next /= q
                 then (steps+1, t') else go (steps+1) t'
    complete initial expected = do
      let (_, (q, _, cells)) = run False 100000 (tape initial)
          here = Set.findMax cells
      q @?= -1
      numeral (length (takeWhile (`Set.member` cells) [here,here-1..])) @?= expected
    check cost start want = do
      let (steps, (q, x, cells)) = run True 5000 start
      assertEqual (show (start, want)) cost steps
      assertEqual (show (start, want)) (tape want) (q, 0, Set.map (subtract x) cells)

tests :: TestTree
tests = testGroup "binary backend"
  [ testCase "regrowth at each bracket boundary" checkRegrowth
  , testCase "climb at each call and return" checkClimb
  , ClockSpec.tests loadFunctions
  , MatrixSpec.tests
  , testCase "stage zero and the initial boop" $
      asPX "def stream = fun i -> i" "stream" [0 .. 7]
  , testCase "pattern matching, shadowing and structural equality" $
      asPX (Text.unlines
        [ "def smaller = fun n -> case n of { _ :: t -> t ; [] -> [] }"
        , "def stream = fun i -> let x = [i, smaller i] in"
        , "  if x == [[[]], []] then [x, x] else let x = smaller i in x" ])
        "stream" [0, 2, 1, 2]
  , testCase "recursive catalogue" $ do
      src <- amplifier
      asPX src "catalogue" [1, 2, 5]
  , testCase "only the first call rings" $ do
      src <- amplifier
      asPX (src <> "\ndef test = fun i -> rings ([[[]]] :: ([] :: (([[]] :: []) :: []))) i")
        "test" [1, 0]
  , testCase "all two-state guests for eight stages" checkGuests
  , testCase "an older neighbour supplies the next visit" $ do
      src <- amplifier
      asPX (src <> Text.unlines
        [ "\ndef one = succ []"
        , "def always = [] :: ((one :: []) :: [])"
        , "def once = [one] :: ([] :: ((one :: []) :: []))"
        , "def sample = fun i -> fst (reports i [] [once, always] [once, always] [] [])"
        ]) "sample" [1, 1, 1]
  , testCase "the first answer schedules one more contest" $ do
      src <- amplifier
      let small = Text.replace "let guests = catalogue height in"
            "let guests = [[] :: (([[]] :: []) :: [])] in" src
      asPX (small <> "\ndef trial = fun i -> amplify [] i") "trial" [2]
  , testCase "the closed binary contestant" $ do
      src <- amplifier
      m <- compileMachine src "stream"
      (length m.table, m.output) @?= (1182, Booping (989, False) (25, False))
      forM_ m.table $ \(zero, one) ->
        forM_ [zero, one] $ \(_, _, q) ->
          assertBool "transition target" (q >= 0 && q < 1182)
  , testCase "two states per further seed successor" $ do
      src <- amplifier
      let seed n = "def seed = catalogue " <> Text.replicate n "(succ " <> "[]" <> Text.replicate n ")"
      forM_ [4, 5, 6, 7, 10, 20, 40] $ \d -> do
        m <- compileMachine (Text.replace (seed 4) (seed d) src) "stream"
        length m.table @?= 1182 + 2 * (d - 4)
  , testCase "return from a unary call on Nil halts at one slot" $ do
      m <- compileOnce (Text.unlines
        [ "def rec forever = fun x -> forever x"
        , "def run = fun x -> if x == [] then [x] else forever x" ]) "run"
      let halts = [(q, b) | (q, row) <- zip [0 ..] m.table
                          , (b, (_, _, dest)) <- [(False, fst row), (True, snd row)], dest == -1]
      map Halting halts @?= [m.output]
      n <- either assertFailure pure (haltTime 1000000 m)
      haltTime n m @?= Right n
      haltTime (n - 1) m @?= Left "Step limit"
  , testCase "Veblen descent on the blank tape" $ do
      src <- Text.readFile "examples/Shared/BusyBeaver/descent.px"
      run <- loadFunctions src
      let counter n = list (replicate n Nil)
      run "diagonalRank" [Nil, counter 2] >>= (@?= counter 8)
      run "cutRank" [list [counter 2], counter 3] >>= (@?= list (replicate 3 (counter 1)))
      run "smallRank" [Nil] >>= (@?= counter 2)
      small <- compileOnce src "smallRank"
      haltTime 3000000 small @?= Right 2454009
      large <- compileOnce src "beaverFour"
      (length large.table, large.output) @?= (560, Halting (400, False))
  , testCase "using the output as the next tower height" $ do
      src <- Text.readFile "examples/Shared/BusyBeaver/descent.px"
      run <- loadFunctions src
      let one = list [Nil]
          two = list [Nil, Nil]
      run "towerDiagonal" [one] >>= (@?= two)
      run "manyDiagonals" [one, one] >>= (@?= two)
      run "manyDiagonals" [two, Nil] >>= (@?= Nil)
      small <- compileOnce src "smallDiagonal"
      haltTime 2500000 small @?= Right 2349331
      twice <- compileOnce src "metaBeaver"
      (length twice.table, twice.output) @?= (573, Halting (391, False))
      many <- compileOnce src "iteratedBeaver"
      (length many.table, many.output) @?= (601, Halting (409, False))
  , testCase "bounded replay of a divergent call" $ do
      m <- compileOnce "def rec run = fun x -> run x" "run"
      haltTime 1000000 m @?= Left "Step limit"
  , testCase "Hilbert proofs, binding and axiom side conditions" checkProofs
  , testCase "proof counter and preorder decoding" checkCounter
  , testCase "the consistency search has one halting transition" $ do
      src <- consistency
      m <- compileOnce src "contradiction"
      (length m.table, m.output) @?= (2305, Halting (2024, False))
      let edges :: [(Slot, Int)]
          edges = [((q, b), d) | (q, row) <- zip [0 ..] m.table
                               , (b, (_, _, d)) <- [(False, fst row), (True, snd row)]]
      [s | (s, -1) <- edges] @?= [(2024, False)]
      forM_ edges $ \(_, d) -> assertBool "transition target" (d >= -1 && d < 2305)
      haltTime 1000000 m @?= Left "Step limit"
  , testCase "replacing K with falsity makes the binary search halt" $ do
      src <- consistency
      let broken = Text.replace "imp p (imp (formula r) p)" "[]" src
      run <- loadFunctions broken
      run "contradiction" [Nil] >>= (@?= list [list [Nil]])
      m <- compileOnce broken "contradiction"
      haltTime 600000 m @?= Right 596653
  , testCase "a refutation requiring modus ponens" $ do
      src <- consistency
      let broken = Text.replace "imp p (imp (formula r) p)" "neg truth" src
      run <- loadFunctions broken
      let one = list [Nil]
      run "contradiction" [Nil] >>= (@?= list [one, one, one, Nil, Nil, Nil, one, one])
  , testCase "the ceiling formula on valid and invalid halting histories" $
      consistency >>= HistorySpec.check
  , testCase "a supplied ceiling of two makes the direct search return two" $ do
      src <- consistency
      run <- loadFunctions (Text.replace "conclude (snd candidate)" "ceiling [[], []]" src)
      run "diagonal" [Nil] >>= (@?= list [Nil, Nil])
  , testCase "the direct diagonal fits its declared budget" $ do
      src <- consistency
      m <- compileOnce src "diagonal"
      (length m.table, m.output) @?= (3382, Halting (3103, False))
      forM_ (zip [0 ..] m.table) $ \(q, row) ->
        forM_ [(False, fst row), (True, snd row)] $ \(b, (_, _, dest)) ->
          if (q, b) == (3103 :: Int, False)
            then dest @?= -1
            else assertBool "transition target" (dest >= 0 && dest < 3382)
  , testCase "reject programs outside the fragment" $
      forM_ ["fun x -> Y", "fun x -> fun y -> x", "fun x -> x x", "fun x -> f x"] $ \body ->
        assertBool "bad program compiled" $
          isLeft (parseStream "test" ("def f = " <> body) "f")
  ]
