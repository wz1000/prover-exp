module LevelSpec (tests) where

import Data.Functor.Identity (runIdentity)
import Data.Text (Text)
import Data.Text qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

import Script.Load
import Surface.Level (raise)
import Surface.Parser (parseProgram)
import Surface.Syntax

parse :: [Text] -> Either Text [Decl]
parse = parseProgram "test" . Text.unlines

-- | The declarations raised by some levels are the others.
raises :: Int -> [Text] -> [Text] -> Assertion
raises by before after = (parse before >>= traverse (raise by)) @?= parse after

-- | Check the first of some files held in memory, at a level if given.
checkAt :: Maybe Int -> [(FilePath, [Text])] -> Either Text Loaded
checkAt level files = case files of
  (first, _) : _ -> runIdentity (loadAt (pure . (`lookup` texts)) 100000 level first)
  [] -> Left "no files"
  where
    texts = [(path, Text.unlines source) | (path, source) <- files]

accepted :: [(FilePath, [Text])] -> Assertion
accepted files = either (assertFailure . Text.unpack) (const (pure ())) (checkAt Nothing files)

refused :: Text -> [(FilePath, [Text])] -> Assertion
refused reason files = case checkAt Nothing files of
  Left e | reason `Text.isInfixOf` e -> pure ()
  Left e -> assertFailure ("refused, but for another reason:\n" <> Text.unpack e)
  Right _ -> assertFailure "accepted"

-- | What level 0 has to give the theory below.
base :: (FilePath, [Text])
base =
  ( "base.px"
  ,
    [ "theorem identities_are_types_at_zero : forall a b. Id Tree a b type at 0"
    , "proof intro a b constructor id { constructor tree } { right reflexivity } { right reflexivity } qed"
    , "theorem no_universe_at_zero : forall x. not (U x type at 0)"
    , "proof intro x isType invert isType qed"
    ]
  )

-- | A theory for level 1 that stands on the one below it.
step :: (FilePath, [Text])
step =
  ( "step.px"
  ,
    [ "level 1 above base"
    , "theorem identities_are_types : forall a b. Id Tree a b type at 1"
    , "proof intro a b constructor lower exact the(forall a b. Id Tree a b type at 0)[a, b] qed"
    , "theorem the_universe_below_is_a_type : U 0 type at 1 proof constructor universe-0 qed"
    , "theorem no_universe_above : forall x. not (U (S :: x) type at 1)"
    , "proof intro x isType invert isType exact the(forall x. not (U x type at 0))[S :: x] isType1 qed"
    ]
  )

-- | A theory for level 1 that uses another.
uses :: (FilePath, [Text])
uses =
  ( "uses.px"
  ,
    [ "level 1"
    , "import step"
    , "import shared"
    , "theorem an_identity_is_a_type : Id Tree A A type at 1 proof exact identities_are_types[A, A] qed"
    ]
  )

shared :: (FilePath, [Text])
shared = ("shared.px", ["theorem same : A = A proof reflexivity qed"])

tests :: TestTree
tests =
  testGroup
    "levels"
    [ testGroup
        "syntax"
        [ testCase "a file says first the level it is written for, and imports at a level" $
            parse ["level 1 above base", "import a at 2", "import b"]
              @?= Right [Level 1 (Just "base"), Import "a" (Just 2), Import "b" Nothing]
        , testCase "and only first" $
            either (const (pure ())) (const (assertFailure "parsed")) (parse ["import b", "level 1"])
        , testCase "a name refers to a theory at a level" $
            parse ["theorem t : A = A proof exact same@2 qed"]
              @?= Right [Theorem "t" (FEqual (TAtom "A") (TAtom "A")) [Step 1 (Exact (Known "same@2")) []]]
        , testCase "but is not declared with one" $
            case parse ["theorem t@2 : A = A proof reflexivity qed"] of
              Left e | "a level is given by importing" `Text.isInfixOf` e -> pure ()
              other -> assertFailure (show other)
        ]
    , testGroup
        "raising"
        [ testCase "the level of a judgement" $
            raises
              2
              ["theorem t : forall a b. a = b in Tree at 1 -> Id Tree a b type at 0 proof qed"]
              ["theorem t : forall a b. a = b in Tree at 3 -> Id Tree a b type at 2 proof qed"]
        , testCase "the level of a universe, a numeral or not" $
            raises
              2
              ["define d(x) := U 0 type at 1 /\\ U (S :: x) type at 1"]
              ["define d(x) := U 2 type at 3 /\\ U (S :: S :: S :: x) type at 3"]
        , testCase "the level of a predicate written as a tree" $
            raises
              1
              ["notation p() := [Atomic (SameType 0) [A, B], Atomic (SameMember 1) [A, B, C]]"]
              ["notation p() := [Atomic (SameType 1) [A, B], Atomic (SameMember 2) [A, B, C]]"]
        , testCase "in programs, their patterns and the code in terms" $
            raises
              2
              [ "def f = fun q -> case q of { SameType 0 -> U 1 ; SameMember n -> U n ; _ -> 0 }"
              , "notation c() := code(U 0)"
              ]
              [ "def f = fun q -> case q of { SameType 2 -> U 3 ; SameMember (S :: S :: n) -> U (S :: S :: n) ; _ -> 0 }"
              , "notation c() := code(U 2)"
              ]
        , testCase "in proofs: shapes, facts and the clauses of universes" $
            raises
              1
              [ "theorem t : U 0 type at 1 proof"
              , "  have h : U 0 type at 1 { constructor universe-0 }"
              , "  find U 0 type at 1 as g exact the(U 0 type at 1)"
              , "qed"
              ]
              [ "theorem t : U 1 type at 2 proof"
              , "  have h : U 1 type at 2 { constructor universe-1 }"
              , "  find U 1 type at 2 as g exact the(U 1 type at 2)"
              , "qed"
              ]
        , testCase "and in the terms every tactic is given" $
            raises
              1
              [ "theorem t : A = A proof"
              , "  exists (U 0) let x := U 0 by_cases x = U 0 as h apply f[U 0] (g[U 0] h)"
              , "  cases f[U 0] as h invert f[U 0] rewrite f[U 0] in h constructor sigma with c := U 0"
              , "qed"
              ]
              [ "theorem t : A = A proof"
              , "  exists (U 1) let x := U 1 by_cases x = U 1 as h apply f[U 1] (g[U 1] h)"
              , "  cases f[U 1] as h invert f[U 1] rewrite f[U 1] in h constructor sigma with c := U 1"
              , "qed"
              ]
        , testCase "and no other numeral" $
            raises 3 ["define d(x) := x = [0, S :: 1, U] /\\ Eval 0 x x x"] ["define d(x) := x = [0, S :: 1, U] /\\ Eval 0 x x x"]
        , testCase "a level does not go below zero" $
            (parse ["define d(x) := x type at 0"] >>= traverse (raise (-1))) @?= Left "there is no level -1"
        ]
    , testGroup
        "importing"
        [ testCase "a theory is checked at the level it is imported at" $
            accepted
              [ ("main.px", ["import step at 3", "theorem t : Id Tree A B type at 3 proof exact identities_are_types@3[A, B] qed"])
              , step
              , base
              ]
        , testCase "on itself one level below, down to what it stands on" $
            accepted
              [ ("main.px", ["import step at 3", "theorem t : not (U 3 type at 3) proof exact no_universe_above@3[Z] qed"])
              , step
              , base
              ]
        , testCase "with what it imports for a level, and sharing the rest" $
            accepted
              [ ("main.px", ["import uses at 2", "import uses at 3", "theorem t : Id Tree A A type at 3 proof exact an_identity_is_a_type@3 qed"])
              , uses
              , step
              , base
              , shared
              ]
        , testCase "its names are kept apart from those at other levels" $
            accepted
              [ ( "main.px"
                , [ "import step"
                  , "import step at 2"
                  , "theorem t : U 0 type at 1 /\\ U 1 type at 2"
                  , "proof split { exact the_universe_below_is_a_type } { exact the_universe_below_is_a_type@2 } qed"
                  ]
                )
              , step
              , base
              ]
        , testCase "a theory at a level is named so" $
            fmap (map fst . (.proved)) (checkAt (Just 2) [step, base])
              @?= Right ["no_universe_above@2", "the_universe_below_is_a_type@2", "identities_are_types@2"]
        , testCase "names declared twice clash at every level" $
            refused
              "same@2 is declared in both"
              [ ("main.px", ["import one at 2", "import two at 2"])
              , ("one.px", ["level 1", "theorem same : A = A proof reflexivity qed"])
              , ("two.px", ["level 1", "theorem same : A = A proof reflexivity qed"])
              ]
        , testCase "only a theory written for a level is imported at one" $
            refused "shared.px is written for no level" [("main.px", ["import shared at 2"]), shared]
        , testCase "and not below what it stands on" $
            refused
              "has nothing below level 1"
              [("main.px", ["import high at 0"]), ("high.px", ["level 1 above shared"]), shared]
        , testCase "a theorem is found by what it states" $
            accepted [("main.px", ["import shared", "theorem t : A = A proof exact the(A = A) qed"]), shared]
        ]
    ]
