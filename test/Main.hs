module Main (main) where

import Test.Tasty (defaultMain, testGroup)

import EvalSpec qualified

main :: IO ()
main = defaultMain (testGroup "prover-exp" [EvalSpec.tests])
