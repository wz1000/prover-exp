module TheoremSpec (tests) where

import DeBruijn (pattern I1, pattern I2, pattern IZ)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import TacticSpec (proved)
import Theorems.Divergence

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
    , testCase "the proof replays" $ do
        thm <- proved omegaDiverges
        either (Left . show) (Right . (.concl)) (check thm.proof) @?= Right thm.concl
    ]
