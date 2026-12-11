module SurfaceSpec (tests) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

import Kernel.Code
import Kernel.Tree
import Script.Load (Loaded (..), load)
import Script.Run (Context (..))
import Surface.Compile
import Surface.Parser
import TacticSpec (agrees)

definitions :: Text -> Either Text Globals
definitions source = (.context.globals) <$> (parseProgram "test" source >>= load 100000)

run :: Text -> Either Text Tree
run source = definitions source >>= maybe (Left "no main") Right . Map.lookup "main"

gives :: Text -> Tree -> Assertion
gives source expected = run source @?= Right expected

fails :: Text -> Text -> Assertion
fails source reason = case run source of
  Left e | reason `Text.isInfixOf` e -> pure ()
  other -> assertFailure ("expected failure mentioning " <> show reason <> ", got " <> show other)

arithmetic :: Text
arithmetic =
  Text.unlines
    [ "def rec add = fun m n -> case m of { 0 -> n ; S :: k -> S :: add k n }"
    , "def rec length = fun xs -> case xs of { [] -> 0 ; x :: rest -> S :: length rest }"
    ]

tests :: TestTree
tests =
  testGroup
    "surface"
    [ testCase "application" $ "def main = (fun x -> x) A" `gives` "A"
    , testCase "an atom applied to arguments is a list" $
        "def main = Foo A (Bar B)" `gives` list ["Foo", "A", list ["Bar", "B"]]
    , testCase "numbers are numerals" $ "def main = 2" `gives` Succ (Succ Zero)
    , testCase "recursion" $
        (arithmetic <> "def main = [add 2 3, length [A, B, C]]") `gives` list [numeral 5, numeral 3]
    , testCase "the first matching alternative is taken" $
        Text.unlines
          [ "def classify = fun t ->"
          , "  case t of { Leaf -> 0 ; Node l r -> 1 ; x :: y -> 2 ; _ -> 3 }"
          , "def main = [classify Leaf, classify (Node A B), classify (A :: B), classify C]"
          ]
          `gives` list (map numeral [0, 1, 2, 3])
    , testCase "patterns bind" $
        "def main = case Node A B of { Node l r -> [r, l] }" `gives` list ["B", "A"]
    , testCase "inner bindings shadow outer ones" $
        "def main = let x = A in let x = B in x" `gives` "B"
    , testCase "a function captures only what it uses" $
        "def main = let a = A in let b = B in fun x -> b"
          `gives` Clo ("B" :. Nil) (CVar (Succ Zero))
    , testCase "a function can be taken apart" $
        "def main = case (fun x -> x) of { Clo values body -> body }" `gives` CVar Zero
    , testCase "functions that differ only in variable names are the same" $
        "def main = (fun x -> x) == (fun y -> y)" `gives` "True"
    , testCase "different functions are different" $
        "def main = (fun x -> x) == (fun x -> A)" `gives` "False"
    , testCase "programs are built as data" $
        "def main = (fun f -> App (Quote f) (Quote f)) A" `gives` CApp (CQuote "A") (CQuote "A")
    , testCase "no matching alternative" $ "def main = case A of { B -> C }" `fails` "stuck"
    , testCase "divergence" $
        "def rec loop = fun x -> loop x\ndef main = loop A" `fails` "ran out of steps"
    , testCase "unbound variable" $ "def main = x" `fails` "unbound variable x"
    , testCase "recursion must define a function" $
        "def rec x = A\ndef main = x" `fails` "must bind a function"
    , testCase "syntax error" $ "def main = (A" `fails` "unexpected"
    , testCase "compiled code evaluates by the clauses as the evaluator runs it" $ do
        code <- either (assertFailure . Text.unpack) pure $ do
          globals <- definitions arithmetic
          parseExp "test" "add 2 (length [A, B])" >>= compileExp globals
        agrees Nil code
    ]
