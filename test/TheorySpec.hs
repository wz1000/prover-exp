module TheorySpec (tests) where

import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import DeBruijn (pattern I1, pattern I2, pattern I3, pattern I4, pattern IZ)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Script.Load
import Surface.Parser (parseProgram)

-- | The theorems a file proves, latest first.
theory :: FilePath -> IO [(Text, Thm)]
theory file = do
  source <- Text.readFile file
  case parseProgram file source >>= load 100000 of
    Left e -> assertFailure (Text.unpack e)
    Right loaded -> pure loaded.proved

proves :: FilePath -> Text -> Fm0 -> TestTree
proves file name statement = testCase (Text.unpack name) $ do
  theorems <- theory file
  case lookup name theorems of
    Nothing -> assertFailure "not stated"
    Just thm -> do
      thm.hyps @?= mempty
      thm.concl @?= statement

halts :: Tm ctx -> Fm ctx
halts code = Ex "k" (Ex "v" (Eval (bound I1) Nil (weaken (weaken code)) (bound IZ)))

decides :: Tm ctx -> Fm ctx
decides h =
  All "c" $
    And
      (Ex "w" answer)
      (All "w" (Imp answer (And (Imp isTrue (halts code)) (Imp (halts code) isTrue))))
  where
    answer = applies (weaken (weaken h)) code (bound IZ)
    code = bound I1
    isTrue = Equal (bound IZ) "True"

applySelf, omega :: T v
applySelf = CApp (CVar Zero) (CVar Zero)
omega = CApp (CLam (CQuote Nil) applySelf) (CLam (CQuote Nil) applySelf)

tests :: TestTree
tests =
  testGroup
    "theories"
    [ testGroup
        "computability"
        [ proves computability "self_application_loops" $
            All "k" (All "v" (Imp (Eval (bound I1) (Clo Nil applySelf :. Nil) applySelf (bound IZ)) Bot))
        , proves computability "omega_diverges" $
            All "k" (All "r" (All "v" (Imp (Eval (bound I2) (bound I1) omega (bound IZ)) Bot)))
        , proves computability "halting" $ All "h" (Imp (decides (bound IZ)) Bot)
        , proves computability "variable_at_any_depth" $
            let at depth = Eval (bound depth) (bound I1) (CVar (bound I4)) (bound IZ)
             in (All "n" . All "k" . All "j" . All "r" . All "v") (Imp (at I3) (at I2))
        , testCase "the proofs replay" $ do
            theorems <- theory computability
            mapM_ (\(_, thm) -> either (Left . show) (Right . (.concl)) (check thm.proof) @?= Right thm.concl) theorems
        ]
    ]
  where
    computability = "theories/computability.px"
