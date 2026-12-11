module ScriptSpec (tests) where

import Data.Text (Text)
import Data.Text qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase)

import Script.Load
import Surface.Parser (parseProgram)

check :: [Text] -> Either Text Loaded
check source = parseProgram "test" (Text.unlines source) >>= load 100000

accepted :: [Text] -> Assertion
accepted source = either (assertFailure . Text.unpack) (const (pure ())) (check source)

refused :: Text -> [Text] -> Assertion
refused reason source = case check source of
  Left e | reason `Text.isInfixOf` e -> pure ()
  Left e -> assertFailure ("refused, but for another reason:\n" <> Text.unpack e)
  Right _ -> assertFailure "accepted"

tests :: TestTree
tests =
  testGroup
    "scripts"
    [ testCase "introduction and use of a hypothesis" $
        accepted ["theorem t : forall x. x = A -> x = A proof intro x h exact h qed"]
    , testCase "a conjunction is proved in parts" $
        accepted ["theorem t : A = A /\\ B = B proof split { reflexivity } { reflexivity } qed"]
    , testCase "a disjunction is proved from either side" $
        accepted
          [ "theorem l : A = A \\/ A = B proof left reflexivity qed"
          , "theorem r : A = B \\/ A = A proof right reflexivity qed"
          ]
    , testCase "a witness proves an existential" $
        accepted ["theorem t : exists x. x = A proof exists A reflexivity qed"]
    , testCase "a fact is taken apart with names for its parts" $
        accepted
          [ "theorem t : (exists x. x = A /\\ x = B) -> False"
          , "proof"
          , "  intro h"
          , "  cases h as [x isA isB]"
          , "  rewrite isA in isB"
          , "  contradiction"
          , "qed"
          ]
    , testCase "cases on a disjunction leave one goal each" $
        accepted
          [ "theorem t : forall x. x = A \\/ x = B -> not (x = C)"
          , "proof"
          , "  intro x h same"
          , "  cases h"
          , "  { rewrite same in h1 contradiction }"
          , "  { rewrite same in h1 contradiction }"
          , "qed"
          ]
    , testCase "equality of trees is decidable" $
        accepted
          [ "theorem t : forall x. x = A \\/ not (x = A)"
          , "proof intro x by_cases x = A as h { left exact h } { right exact h } qed"
          ]
    , testCase "rewriting the goal" $
        accepted
          [ "theorem t : forall x y. x = y -> [x, x] = [y, y]"
          , "proof intro x y h rewrite h reflexivity qed"
          ]
    , testCase "induction over trees" $
        accepted
          [ "theorem t : forall x. not (x = x :: x)"
          , "proof"
          , "  intro x"
          , "  induction x"
          , "  { intro h cases atom[x, x] h }"
          , "  { intro h"
          , "    cases h as [e1 e2]"
          , "    rewrite <- e2 in e1"
          , "    rewrite e1 in e2"
          , "    exact ih1 e2"
          , "  }"
          , "qed"
          ]
    , testCase "a theorem can be applied, its premises found among the hypotheses" $
        accepted
          [ "theorem swap : forall x y. x = y -> y = x proof intro x y h symmetry exact h qed"
          , "theorem t : forall a. a = A -> A = a proof intro a h apply swap qed"
          ]
    , testCase "an implication is supplied with premises" $
        accepted
          [ "theorem swap : forall x y. x = y -> y = x proof intro x y h symmetry exact h qed"
          , "theorem t : forall a. a = A -> A = a proof intro a h exact swap h qed"
          ]
    , testCase "a hypothesis is found by its shape, naming what it leaves open" $
        accepted
          [ "theorem t : forall a. (exists b. a = Foo b) -> exists c. a = Foo c"
          , "proof intro a h cases h find a = Foo w as found exists w exact found qed"
          ]
    , testCase "a formula can be defined and a tree given a notation" $
        accepted
          [ "notation twice(x) := [x, x]"
          , "define doubled(x, y) := y = twice(x)"
          , "theorem t : doubled(A, [A, A]) proof reflexivity qed"
          ]
    , testCase "running a program" $
        accepted
          [ "def flip = fun p -> case p of { a :: b -> b :: a }"
          , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
          , "theorem t : applies(flip, A :: B, B :: A) proof evaluate qed"
          ]
    , testCase "a proof must finish" $
        refused "still to prove" ["theorem t : A = A /\\ B = B proof split { reflexivity } { } qed"]
    , testCase "a proof must stop when it has finished" $
        refused "nothing is left to prove" ["theorem t : A = A proof reflexivity reflexivity qed"]
    , testCase "each case needs its proof" $
        refused "more cases than proofs" ["theorem t : A = A /\\ B = B proof split { reflexivity } qed"]
    , testCase "and there are no proofs without cases" $
        refused "0 cases, but 1 proofs" ["theorem t : A = A proof reflexivity { reflexivity } qed"]
    , testCase "a false equation is not reflexivity" $
        refused "identical trees" ["theorem t : A = B proof reflexivity qed"]
    , testCase "a variable must be in scope" $
        refused "unknown variable x" ["theorem t : x = x proof reflexivity qed"]
    , testCase "a name cannot be introduced twice" $
        refused "already in use" ["theorem t : forall x y. x = y -> x = y proof intro x x h exact h qed"]
    , testCase "a failure shows the goal" $
        refused "⊢ a = B" ["theorem t : forall a. a = A -> a = B proof intro a h exact h qed"]
    ]
