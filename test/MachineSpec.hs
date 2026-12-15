module MachineSpec (tests) where

import Control.Monad (forM, forM_)
import Data.Bits (testBit)
import Data.Either (isLeft)
import Data.IntSet qualified as Set
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))

import Binary
import Compiler
import HistorySpec qualified
import Kernel.Code
import Kernel.Eval
import Kernel.Tree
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

tests :: TestTree
tests = testGroup "binary backend"
  [ testCase "stage zero and the initial boop" $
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
