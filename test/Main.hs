module Main (main) where

import Test.Tasty (defaultMain, testGroup)

import AgdaSpec qualified
import EvalSpec qualified
import KernelSpec qualified
import LevelSpec qualified
import MachineSpec qualified
import ScriptSpec qualified
import SelfSpec qualified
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
      , SurfaceSpec.tests
      , ScriptSpec.tests
      , LevelSpec.tests
      , MachineSpec.tests
      , TheorySpec.tests
      , SelfSpec.tests
      , AgdaSpec.tests
      , TheorySpec.heaviest
      ]
