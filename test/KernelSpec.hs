module KernelSpec (tests) where

import Control.Monad (forM_)
import Data.Either (isLeft)
import Data.List (sort)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Data.Void (absurd)
import DeBruijn (pattern IZ)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))

import Kernel.Atom qualified as A
import Kernel.Code
import Kernel.Definition (arity)
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree

proves :: Either Error Thm -> Fm0 -> Assertion
proves result p = case result of
  Left e -> assertFailure (show e)
  Right thm -> do
    thm.hyps @?= mempty
    thm.concl @?= p

rejects :: Either Error Thm -> Assertion
rejects = \case
  Left _ -> pure ()
  Right thm -> assertFailure ("proved " <> show thm.concl)

x, y :: Tm ctx
x = free "x"
y = free "y"

aIsB :: Fm0
aIsB = Equal "A" "B"

identity :: Tree
identity = CLam (CQuote Nil) (CVar Zero)

selfApply :: Tree
selfApply = CLam (CQuote Nil) (CApp (CVar Zero) (CVar Zero))

everyTreeEqualsItself :: Either Error Thm
everyTreeEqualsItself = do
  atomCase <- by (Refl x) >>= by . ImpI (instantiate x notPair) >>= by . AllI "x"
  let xx = Equal x x
      yy = Equal y y
  pairCase <-
    by (Refl (x :. y)) >>= by . ImpI yy >>= by . ImpI xx >>= by . AllI "y" >>= by . AllI "x"
  by (Induct (Equal (bound IZ) (bound IZ)) atomCase pairCase)

-- | The tree that every tree equals, if there were one.
equalsAll :: Tm ctx -> Fm ctx
equalsAll t = All "w" (Equal (weaken t) (bound IZ))

-- | @∀z. ¬(∀w. z = w)@, since @A@ and @B@ differ.
nothingEqualsAll :: Either Error Thm
nothingEqualsAll = do
  h <- by (Assume (equalsAll (free "z")))
  isA <- by (AllE "A" h)
  isB <- by (AllE "B" h)
  by (Subst (Equal (bound IZ) "B") isA isB)
    >>= by . Clash
    >>= by . ImpI (equalsAll (free "z"))
    >>= by . AllI "z"

-- | A closed tree, and the same tree with its pairs open.
held, open :: Tm0
held = embed (("A" :. "B") :. "C" :. "D")
open = absurd <$> bare (("A" :. "B") :. "C" :. "D")

tests :: TestTree
tests =
  testGroup
    "kernel"
    [ testGroup "atom numbering"
        [ testCase "the reserved codes have fixed spellings" $
            map (A.toText . A.fromNatural) [0 .. 22]
              @?= [ "Nil", "Z", "S", "Var", "Quote", "Pair", "Lam", "App", "Let", "Split", "Eq", "Clo", "True", "False"
                  , "Nat", "Tree", "Pi", "Isect", "Sigma", "Set", "Id", "U", "Refl"
                  ]
        , testCase "all codes round trip, including beyond a machine word" $
            forM_ ([0 .. 255] <> [2 ^ (513 :: Int), 10 ^ (1000 :: Int) - 1]) $ \n ->
              A.toNatural (A.fromNatural n) @?= n
        , testCase "spelling, equality and order survive numbering" $ do
            let names = ["", "Nil", "Z", "S", "nil", "Eq", "Eq ", "U", "x", "π", "🌿", "é", "e\x301", "a\0b"]
                  <> map Text.singleton (['\0' .. '\x7f'] <> ['\xd7ff', '\xe000', '\x10ffff'])
                labels = map A.fromText names
            map (A.toText . A.fromNatural . A.toNatural) labels @?= names
            map A.toText (sort labels) @?= sort names
            Set.size (Set.fromList labels) @?= Set.size (Set.fromList names)
        ]
    , testGroup "MarkovNil"
        [ testCase "enabled by default and rejected in base mode" $ do
            rejects (byWith Base MarkovNil)
            by MarkovNil `proves` markovNil
            byWith WithMarkov MarkovNil `proves` markovNil
            let actual = Proof (AllE x (Proof (Cited "mp" (Proof MarkovNil))))
            assertBool "accepted a nested axiom" (isLeft (checkWith Base actual))
        , testCase "a theorem carries the requirements of all its premises" $ do
            mp <- either (assertFailure . show) pure (byWith WithMarkov MarkovNil)
            rejects (byWith Base (Cited "mp" mp))
            rejects (byWith Base (AllE x mp))
            ordinary <- either (assertFailure . show) pure (byWith WithMarkov (Refl x))
            byWith Base (Cited "mp" ordinary) `proves` Equal x x
        , testCase "only double negation of the required evaluation is eliminated" $ do
            let run env result = Ex "k" (Eval (bound IZ) env (free "x") result)
                success = run Nil Nil
                no p = Imp p Bot
                use p = do
                  mp <- byWith WithMarkov MarkovNil >>= byWith WithMarkov . AllE x
                  h <- byWith Base (Assume p)
                  byWith WithMarkov (ImpE mp h)
            forM_ [no success, no (no aIsB), no (no (run "A" Nil)), no (no (run Nil "A"))] (rejects . use)
            let possible = no (no success)
            result <- either (assertFailure . show) pure (use possible)
            result.hyps @?= Set.singleton possible
            result.concl @?= success
            result.requires @?= WithMarkov
            assumption <- either (assertFailure . show) pure (byWith WithMarkov (Assume markovNil))
            assumption.hyps @?= Set.singleton markovNil
            assumption.requires @?= Base
        ]
    , testGroup
        "a tree is the same however its closed parts are held"
        [ testCase "whole or open" $ do
            open @?= held
            held @?= open
            compare open held @?= EQ
        , testCase "inside another" $ do
            (open :. x) @?= (held :. x :: Tm0)
            compare (x :. held) (x :. open :: Tm0) @?= EQ
        , testCase "when a variable in it is replaced" $
            ((("A" :. x) :. "C" :. y :: Tm0) >>= \case Free "x" -> "B"; _ -> "D") @?= held
        , testCase "and its halves are its halves" $ case held of
            l :. r -> (l, r) @?= ("A" :. "B", "C" :. "D")
            _ -> assertFailure "not a pair"
        , testCase "atoms come first, and variables last" $
            sort [x, held, "B", "A" :. "A", "A", open :. "A"]
              @?= ["A", "B", "A" :. "A", held, held :. "A", x :: Tm0]
        , testCase "a different tree is different" $ do
            (held == embed (("A" :. "B") :. "C" :. "E")) @?= False
            (open == "A" :. x) @?= False
        ]
    , testCase "reflexivity" $ by (Refl "A") `proves` Equal "A" "A"
    , testCase "implication" $
        (by (Assume aIsB) >>= by . ImpI aIsB) `proves` Imp aIsB aIsB
    , testCase "generalisation" $
        (by (Refl x) >>= by . AllI "x") `proves` All "x" (Equal (bound IZ) (bound IZ))
    , testCase "generalising a variable that a hypothesis mentions is rejected" $
        rejects (by (Assume (Equal x "A")) >>= by . AllI "x")
    , testCase "instantiation" $
        (by (Refl x) >>= by . AllI "x" >>= by . AllE "B") `proves` Equal "B" "B"
    , testCase "instantiating with a variable named like a bound one does not capture it" $ do
        let w = free "w"
        (nothingEqualsAll >>= by . AllE w) `proves` Imp (equalsAll w) Bot
        rejects $ do
          everythingEqualsItself <- by (Refl w) >>= by . AllI "w"
          atW <- nothingEqualsAll >>= by . AllE w
          by (ImpE atW everythingEqualsItself)
    , testCase "distinct atoms are unequal" $
        (by (Assume aIsB) >>= by . Clash >>= by . ImpI aIsB) `proves` Imp aIsB Bot
    , testCase "an atom is not a pair" $
        rejects (by (Assume (Equal "A" "A")) >>= by . Clash)
          >> (by (Assume aIsPair) >>= by . Clash >>= by . ImpI aIsPair) `proves` Imp aIsPair Bot
    , testCase "a variable clashes with nothing" $
        rejects (by (Assume (Equal x "A")) >>= by . Clash)
    , testCase "pairs are injective" $ do
        let eq = Equal (x :. "A") (y :. "B")
        (by (Assume eq) >>= by . PairInj1 >>= by . ImpI eq) `proves` Imp eq (Equal x y)
        (by (Assume eq) >>= by . PairInj2 >>= by . ImpI eq) `proves` Imp eq aIsB
    , testCase "substitution" $ do
        let eq = Equal x y
        (by (Assume eq) >>= \h -> by (Refl x) >>= by . Subst (Equal (bound IZ) x) h >>= by . ImpI eq)
          `proves` Imp eq (Equal y x)
    , testCase "an existential witness is used abstractly" $ do
        let some = Ex "z" (Equal (bound IZ) "A")
            reintroduce = do
              h <- by (Assume some)
              body <- by (Assume (Equal x "A")) >>= by . ExI "z" (Equal (bound IZ) "A") x
              by (ExE "x" h body) >>= by . ImpI some
        reintroduce `proves` Imp some some
    , testCase "an existential witness cannot escape" $
        rejects $ do
          h <- by (Assume (Ex "z" (Equal (bound IZ) "A")))
          body <- by (Assume (Equal x "A"))
          by (ExE "x" h body)
    , testCase "induction over trees" $
        everyTreeEqualsItself `proves` All "t" (Equal (bound IZ) (bound IZ))
    , testCase "induction rejects a pair case for a different motive" $
        rejects $ do
          atomCase <- by (Refl x) >>= by . ImpI (instantiate x notPair) >>= by . AllI "x"
          by (Induct (Equal (bound IZ) (bound IZ)) atomCase atomCase)
    , testCase "running a program" $
        by (EvalRun 100 Nil (CApp identity (CQuote "A")))
          `proves` Eval (numeral 1) Nil (CApp (embed identity) (CQuote "A")) "A"
    , testCase "a program with no value within budget proves nothing" $
        rejects (by (EvalRun 100 Nil (CApp selfApply selfApply)))
    , testGroup "unfolding a predicate and folding it back" $
        [ testCase (show predicate) $
            (by (Assume holds) >>= by . Unfold >>= by . Fold predicate args >>= by . ImpI holds)
              `proves` Imp holds holds
        | predicate <- [Evaluates, SameType 0, SameType 2, SameMember 0, SameMember 2]
        , let args = take (arity predicate) (map free ["k", "r", "c", "v"])
              holds = Atomic predicate args
        ]
    , testCase "folding at the wrong arguments is rejected" $
        rejects $
          by (Assume (Eval (free "k") (free "r") (free "c") (free "v")))
            >>= by . Unfold
            >>= by . Fold Evaluates [free "k", free "r", free "c", "A"]
    , testCase "a predicate with the wrong number of arguments does not unfold" $
        rejects (by (Assume (Atomic (SameType 0) [free "a"])) >>= by . Unfold)
    , testCase "a proof given a name proves what it did" $
        (by (Refl "A") >>= by . Cited "same") `proves` Equal "A" "A"
    , testGroup "proof bundles"
        [ testCase "a diamond adds one entry per level" $ do
            let level prev i = Proof (Cited (Text.pack (show i)) (Proof (AndE1 (Proof (AndI prev prev)))))
                p = foldl' level (Proof (Refl x)) [1 .. 1000 :: Int]
                graph@(Bundle entries _) = share p
            length entries @?= 1000
            checkBundleWith Base graph `gives` Right (Sequent mempty (Equal x x))
        , testCase "equal labels do not identify different proofs" $ do
            let named t = Proof (Cited "a" (Proof (Refl t)))
                both = Proof (AndI (named x) (named y))
                p = Proof (Cited "a" both)
            checkWith Base p `gives` Right (Sequent mempty (And (Equal x x) (Equal y y)))
        , testCase "a repeated label cannot smuggle in MarkovNil" $ do
            let named r = Proof (Cited "a" (Proof r))
                p = Proof (AndI (named (Refl x)) (named MarkovNil))
            assertBool "accepted a disabled leaf" (isLeft (checkWith Base p))
        , testCase "forward references and circular references fail" $ do
            let rejected entries = isLeft (checkBundleWith Base (Bundle entries (Cite "a")))
            assertBool "missing" (rejected [])
            assertBool "self" (rejected [("a", Cite "a")])
            assertBool "forward" (rejected [("a", Cite "b"), ("b", Apply (Refl x))])
            assertBool "cycle" (rejected [("a", Cite "b"), ("b", Cite "a")])
        , testCase "a citation retains its hypotheses and the table it saw" $ do
            let entries = [("a", Apply (Assume aIsB)), ("b", Cite "a"), ("a", Cite "missing")]
            checkBundleWith Base (Bundle entries (Cite "b")) `gives` Right (Sequent (Set.singleton aIsB) aIsB)
            assertBool "used a shadowed entry" (isLeft (checkBundleWith Base (Bundle entries (Cite "a"))))
            checkBundleWith Base (Bundle entries (Apply (ImpI aIsB (Cite "b"))))
              `gives` Right (Sequent mempty (Imp aIsB aIsB))
        ]
    , testCase "a proof replays to the theorem it came from" $
        case everyTreeEqualsItself of
          Left e -> assertFailure (show e)
          Right thm -> fmap (.concl) (check thm.proof) `gives` Right thm.concl
    ]
  where
    aIsPair = Equal "A" (x :. y)
    gives result expected = either (Left . show) Right result @?= expected
