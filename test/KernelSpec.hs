module KernelSpec (tests) where

import Control.Exception (SomeException, evaluate, try)
import DeBruijn
  ( EmptyCtx
  , Idx
  , Lvl
  , Sinkable (..)
  , idxToInt
  , lvlToIdx
  , lvlZ
  , sink
  , pattern IZ
  , pattern SZ
  )
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

import Kernel.Code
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

-- | A use of a level that nothing can honestly move to a larger context.
newtype FromLvl ctx = FromLvl (Lvl ctx -> Lvl EmptyCtx)

instance Sinkable FromLvl where
  mapLvl _ _ = error "cannot be sunk"

-- | An index into no variables at all, if sinking were a coercion. The
-- kernel trusts every 'Idx' to be in range, so there must be no such
-- thing.
outOfScope :: Idx EmptyCtx
outOfScope = case sink (FromLvl id) of
  FromLvl f -> lvlToIdx SZ (f (lvlZ SZ))

tests :: TestTree
tests =
  testGroup
    "kernel"
    [ testCase "an index cannot be conjured out of scope" $
        try (evaluate (idxToInt outOfScope)) >>= \case
          Left (_ :: SomeException) -> pure ()
          Right n -> assertFailure ("made the index " <> show n)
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
    , testCase "unfolding evaluation and folding it back" $ do
        let run = Eval (free "k") (free "r") (free "c") (free "v")
        (by (Assume run) >>= by . EvalUnfold >>= by . EvalFold (free "k") (free "r") (free "c") (free "v") >>= by . ImpI run)
          `proves` Imp run run
    , testCase "folding at the wrong arguments is rejected" $
        rejects $
          by (Assume (Eval (free "k") (free "r") (free "c") (free "v")))
            >>= by . EvalUnfold
            >>= by . EvalFold (free "k") (free "r") (free "c") "A"
    , testCase "a proof replays to the theorem it came from" $
        case everyTreeEqualsItself of
          Left e -> assertFailure (show e)
          Right thm -> fmap (.concl) (check thm.proof) `gives` Right thm.concl
    ]
  where
    aIsPair = Equal "A" (x :. y)
    gives result expected = either (Left . show) Right result @?= expected
