module Main (main) where

import Test.Tasty (defaultMain, testGroup)

import EvalSpec qualified
import KernelSpec qualified
import SurfaceSpec qualified
import TacticSpec qualified
import TheorySpec qualified

main :: IO ()
main =
  defaultMain $
    testGroup
      "prover-exp"
      [ EvalSpec.tests
      , KernelSpec.tests
      , TacticSpec.tests
      , TheorySpec.tests
      , SurfaceSpec.tests
      ]
