module TheoremSpec (tests) where

import DeBruijn (pattern I1, pattern I2, pattern IZ)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Tactic (exI)
import Tactic.Eval (evaluate)
import TacticSpec (proved)
import Theorems.Divergence
import Theorems.Halting

tests :: TestTree
tests =
  testGroup
    "theorems"
    [ testCase "self-application loops" $ do
        thm <- proved selfApplicationLoops
        thm.hyps @?= mempty
        thm.concl
          @?= All "k" (All "v" (Imp (Eval (bound I1) (Clo Nil applySelf :. Nil) applySelf (bound IZ)) Bot))
    , testCase "omega has no value, at any depth, in any environment" $ do
        thm <- proved omegaDiverges
        thm.hyps @?= mempty
        thm.concl
          @?= All "k" (All "r" (All "v" (Imp (Eval (bound I2) (bound I1) omega (bound IZ)) Bot)))
    , testCase "halting and application are not vacuous" $ do
        let identity = Clo Nil (CVar Zero)
        halted <- proved $ evaluate [] Zero Nil (CQuote "A") >>= exI (halts (CQuote "A")) [Zero, "A"]
        halted.hyps @?= mempty
        applied <-
          proved $
            evaluate [] (Succ Zero) Nil (CApp (CQuote identity) (CQuote "A"))
              >>= exI (applies identity "A" "A") [Succ Zero]
        applied.hyps @?= mempty
    , testCase "no program decides halting" $ do
        thm <- proved halting
        thm.hyps @?= mempty
        thm.concl @?= All "h" (Imp (decides (bound IZ)) Bot)
    , testCase "the proofs replay" $ do
        diverges <- proved omegaDiverges
        replayed diverges @?= Right diverges.concl
        undecidable <- proved halting
        replayed undecidable @?= Right undecidable.concl
    ]
  where
    replayed thm = either (Left . show) (Right . (.concl)) (check thm.proof)
