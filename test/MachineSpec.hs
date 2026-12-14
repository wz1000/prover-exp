module MachineSpec (tests) where

import Control.Monad (forM, forM_)
import Data.Either (isLeft)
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
  fmap (map snd) (replay 50000000 (length expected) machine) @?= Right expected

amplifier :: IO Text
amplifier = Text.readFile "examples/Shared/BusyBeaver/amplifier.px"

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
  , testCase "reject programs outside the fragment" $
      forM_ ["fun x -> Y", "fun x -> fun y -> x", "fun x -> x x", "fun x -> f x"] $ \body ->
        assertBool "bad program compiled" $
          isLeft (parseStream "test" ("def f = " <> body) "f")
  ]
