module Main (main) where

import Test.Tasty (defaultMain, testGroup)

import EvalSpec qualified
import KernelSpec qualified

main :: IO ()
main = defaultMain (testGroup "prover-exp" [EvalSpec.tests, KernelSpec.tests])
