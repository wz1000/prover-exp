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
  , testCase "bounded replay of a divergent call" $ do
      m <- compileOnce "def rec run = fun x -> run x" "run"
      haltTime 1000000 m @?= Left "Step limit"
  , testCase "reject programs outside the fragment" $
      forM_ ["fun x -> Y", "fun x -> fun y -> x", "fun x -> x x", "fun x -> f x"] $ \body ->
        assertBool "bad program compiled" $
          isLeft (parseStream "test" ("def f = " <> body) "f")
  ]
