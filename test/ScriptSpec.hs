module ScriptSpec (tests) where

import Data.Functor.Identity (runIdentity)
import Data.Text (Text)
import Data.Text qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

import Encode qualified
import Kernel.Thm (Logic (..), share)
import Kernel.Tree (embed)
import Script.Elaborate (Scope (..))
import Script.Elaborate qualified as Elaborate
import Script.Load
import Script.Run (Context (..))
import Surface.Syntax (Term (..))

check :: [Text] -> Either Text Loaded
check = loadSource 100000 "test" . Text.unlines

-- | Check the first of some files held in memory.
checkFiles :: [(FilePath, [Text])] -> Either Text Loaded
checkFiles files = case files of
  (first, _) : _ -> runIdentity (load (pure . (`lookup` texts)) 100000 first)
  [] -> Left "no files"
  where
    texts = [(path, Text.unlines source) | (path, source) <- files]

lemma :: [Text]
lemma = ["theorem swap : forall x y. x = y -> y = x proof intro x y h symmetry exact h qed"]

-- | A theorem that cites the lemma twice.
twice :: [Text]
twice =
  [ "theorem twice : forall a b. a = b -> b = a /\\ b = a"
  , "proof intro a b h split { exact swap h } { exact swap h } qed"
  ]

-- | A function that counts down, and the start of a proof that what it
-- returns for a successor it returns for the number before.
countdown :: [Text]
countdown =
  [ "def rec count = fun n -> case n of { 0 -> Done ; S :: k -> count k }"
  , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
  , "theorem t : forall n w. applies(count, S :: n, w) -> applies(count, n, w)"
  , "proof"
  , "  intro n w call"
  , "  cases call as [level run]"
  ]

-- | A function that goes down a tree, and the proof that it returns for
-- every tree, as far as the call of itself.
descent :: [Text]
descent =
  [ "def rec count = fun n -> case n of { S :: k -> count k ; _ -> Done }"
  , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
  , "theorem t : forall n. exists w. applies(count, n, w)"
  , "proof"
  , "  intro n"
  , "  induction n as head tail forHead forTail"
  , "  { evaluate_by_cases closed count }"
  , "  { evaluate_by_cases closed count"
  ]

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
    [ testCase "MarkovNil is explicit and checked again when switching modes" $ do
        let source = Text.unlines
              [ "define succeeds(c) := exists k. Eval k Nil c Nil"
              , "theorem run : forall c. not (not succeeds(c)) -> succeeds(c)"
              , "proof intro c possible exact MarkovNil[c] possible qed"
              ]
            file "main.px" = pure (Just "import search")
            file "search.px" = pure (Just source)
            file _ = pure Nothing
        first <- loadMoreWith WithMarkov file 100000 mempty "main.px"
        (_, cache) <- either (assertFailure . Text.unpack) pure first
        loadMoreWith Base file 100000 cache "main.px" >>= \case
          Left problem | "MarkovNil" `Text.isInfixOf` problem -> pure ()
          Left problem -> assertFailure (Text.unpack problem)
          Right _ -> assertFailure "reused a theorem checked with Markov"
    , testCase "introduction and use of a hypothesis" $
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
    , testCase "symbolic execution stops at a call of a named function" $
        accepted (countdown <> ["  symex run depth 4 opaque count", "  evaluate", "qed"])
    , testCase "or before going into the function at all" $
        accepted
          [ "def rec count = fun n -> case n of { 0 -> Done ; S :: k -> count k }"
          , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
          , "theorem t : forall n w. applies(count, n, w) -> applies(count, n, w)"
          , "proof"
          , "  intro n w call"
          , "  cases call as [level run]"
          , "  symex run depth 4 closed count"
          , "  evaluate"
          , "qed"
          ]
    , testCase "and only of a function that is defined" $
        refused "nothing is not a function" $
          countdown <> ["  symex run depth 4 opaque nothing", "  evaluate", "qed"]
    , testCase "a program is run by cases on what its argument may be" $
        accepted
          [ "def kind = fun p -> case p of { A :: b -> One ; a :: b -> Two ; _ -> None }"
          , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
          , "theorem t : forall p. exists w. applies(kind, p, w) proof intro p evaluate_by_cases qed"
          ]
    , testCase "and the goal can say which of several forms the value has" $
        accepted
          [ "def kind = fun p -> case p of { A :: b -> One ; a :: b -> Two ; _ -> None }"
          , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
          , "theorem t : forall p. exists w. applies(kind, p, w) /\\ (w = One \\/ w = Two \\/ w = None)"
          , "proof intro p evaluate_by_cases qed"
          , "theorem u : exists w. applies(kind, A :: B, w) /\\ w = One proof evaluate qed"
          ]
    , testCase "with what a form comes with left to prove" $
        accepted
          [ "def swap = fun p -> case p of { a :: b -> b :: a ; _ -> p }"
          , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
          , "theorem t : forall p. exists w."
          , "  applies(swap, p, w) /\\ (w = p \\/ (exists a b. w = b :: a /\\ applies(swap, w, p)))"
          , "proof intro p evaluate_by_cases evaluate qed"
          ]
    , testCase "what is known of a call is used where other code makes it" $
        accepted
          [ "def rec count = fun n -> case n of { S :: k -> count k ; _ -> Done }"
          , "def twice = fun n -> [count n, count n]"
          , "define applies(f, a, w) := exists k. Eval k Nil (App (Quote f) (Quote a)) w"
          , "theorem t : forall n w. applies(count, n, w) -> applies(twice, n, [w, w])"
          , "proof intro n w known evaluate qed"
          ]
    , testCase "up to a call of a function it is not to go into" $
        refused "still to prove" (descent <> ["  }", "qed"])
    , testCase "and past it when what the call returns is known" $
        accepted $
          descent
            <> [ "    cases forTail as [w level run]"
               , "    symex run depth 4 closed count"
               , "    evaluate"
               , "  }"
               , "qed"
               ]
    , testCase "but not for ever into a function that calls itself" $
        refused "too many cases" (take 3 descent <> ["proof intro n evaluate_by_cases qed"])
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
    , testCase "a name is declared once" $
        refused "t is already declared" $
          ["theorem t : A = A proof reflexivity qed", "theorem t : B = B proof reflexivity qed"]
    , testGroup
        "the proof and the statement of a theorem, as trees"
        [ testCase "are what encoding them gives" $ do
            loaded <- either (assertFailure . Text.unpack) pure (check (lemma <> twice))
            let context = loaded.context
                scope = Scope context.globals context.notations context.abbreviations context.encoded mempty mempty
            thm <- maybe (assertFailure "not proved") pure (lookup "twice" loaded.proved)
            proof <- either (assertFailure . show) pure (Encode.standalone thm.proof)
            Elaborate.term scope (TProofOf "twice") @?= Right (embed proof)
            Elaborate.term scope (TBundleOf "twice") @?= Right (embed (Encode.bundle thm.proof))
            Elaborate.term scope (TNumberedBundleOf "twice") @?= Right (embed (fst (Encode.numberedBundle (share thm.proof))))
            Elaborate.term scope (TStatementOf "twice") @?= Right (embed (Encode.formula thm.concl))
        , testCase "can be stated about" $
            accepted (lemma <> twice <> ["theorem t : proofOf twice = proofOf twice proof reflexivity qed"])
        , testCase "only of a theorem proved before" $ do
            refused "no theorem nothing" ["theorem t : statementOf nothing = A proof reflexivity qed"]
            refused "no theorem t" ["theorem t : bundleOf t = A proof reflexivity qed"]
            refused "no theorem t" ["theorem t : numberedBundleOf t = A proof reflexivity qed"]
        , testCase "and are shown by a mark" $
            refused "⊢ …" (lemma <> ["theorem t : proofOf swap = A proof reflexivity qed"])
        ]
    , testGroup
        "imports"
        [ testCase "an imported theorem can be used" $
            imports
              [ ("main.px", ["import lemmas", "theorem t : forall a. a = A -> A = a proof intro a h exact swap h qed"])
              , ("lemmas.px", lemma)
              ]
        , testCase "a path is taken from the directory of the importing file" $
            imports
              [ ("top/main.px", ["import lib/a", "theorem t : B = B proof exact swap[B, B] same qed"])
              , ("top/lib/a.px", ["import b", "theorem same : B = B proof reflexivity qed"])
              , ("top/lib/b.px", lemma)
              ]
        , testCase "a file reached by two routes is one file" $
            imports
              [ ("main.px", ["import left_", "import right_", "theorem t : A = A proof reflexivity qed"])
              , ("left_.px", ["import lemmas"])
              , ("right_.px", ["import lemmas"])
              , ("lemmas.px", lemma)
              ]
        , testCase "sibling topics share a common import" $
            imports
              [ ("main.px", ["import left/a", "import right/b"])
              , ("left/a.px", ["import ../shared/lemma"])
              , ("right/b.px", ["import ../shared/lemma"])
              , ("shared/lemma.px", lemma)
              ]
        , testCase "a parent above the starting directory is retained" $
            imports [("a.px", ["import ../lemma"]), ("../lemma.px", lemma)]
        , testCase "a cycle through a parent directory is detected" $
            clashes "imports itself" [("a.px", ["import sub/b"]), ("sub/b.px", ["import ../a"])]
        , testCase "only a file's own theorems are counted as its own" $
            fmap (map fst . (.proved)) (checkFiles [("main.px", ["import lemmas", "theorem t : A = A proof reflexivity qed"]), ("lemmas.px", lemma)])
              `gives` Right ["t"]
        , testCase "two files cannot declare the same name" $
            clashes "swap is declared in both" $
              [ ("main.px", ["import one", "import two"])
              , ("one.px", lemma)
              , ("two.px", lemma)
              ]
        , testCase "nor a file what it imports" $
            clashes "swap is already declared, in lemmas.px" [("main.px", "import lemmas" : lemma), ("lemmas.px", lemma)]
        , testCase "a file cannot import itself by way of another" $
            clashes "imports itself" [("a.px", ["import b"]), ("b.px", ["import a"])]
        , testCase "an imported file must exist" $
            clashes "cannot read missing.px" [("main.px", ["import missing"])]
        ]
    ]
  where
    imports files = either (assertFailure . Text.unpack) (const (pure ())) (checkFiles files)
    clashes reason files = case checkFiles files of
      Left e | reason `Text.isInfixOf` e -> pure ()
      Left e -> assertFailure ("refused, but for another reason:\n" <> Text.unpack e)
      Right _ -> assertFailure "accepted"
    gives result expected = either (Left . Text.unpack) Right result @?= expected
