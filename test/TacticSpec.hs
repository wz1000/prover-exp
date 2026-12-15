module TacticSpec (tests, proved, agrees) where

import Data.Text qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Pretty qualified
import Tactic
import Tactic.Eval

proved :: Tactic a -> IO a
proved tactic = case runTactic tactic of
  Left e -> assertFailure (Text.unpack (Pretty.render (failure e)))
  Right a -> pure a

var :: Int -> T v
var = CVar . numeral

lam :: T v -> T v
lam = CLam (CQuote Nil)

identity :: T v
identity = lam (var 0)

-- | The derivation built clause by clause is the theorem the evaluator
-- is trusted for.
agrees :: Tree -> Tree -> Assertion
agrees env code = do
  ran <- either (assertFailure . show) pure (by (EvalRun 1000 env code))
  Eval k _ _ _ <- pure ran.concl
  built <- proved (evaluate unaided [] k (embed env) (embed code))
  built.hyps @?= mempty
  built.concl @?= ran.concl

-- | With the given variable names taken into use.
named :: [Name] -> Tactic a -> Tactic a
named names tactic = mapM_ claim names *> tactic

-- | The leaf's goal, when what it learned has made it an identity.
trivially :: Leaf -> Tactic Thm
trivially leaf = case leaf.goal of
  Equal s t | s == t -> refl s
  _ -> failWith "the goal did not become an identity"

programs :: [(String, Tree, Tree)]
programs =
  [ ("quote", Nil, CQuote "A")
  , ("variables", "A" :. "B" :. "C" :. Nil, CPair (var 2) (var 0))
  , ("application", Nil, CApp identity (CQuote "A"))
  , ("siblings of different depth", Nil, CPair (CApp identity (CApp identity (CQuote "A"))) (CQuote "B"))
  , ("capture", Nil, CApp (CApp (lam (CLam (CPair (var 0) (CQuote Nil)) (var 1))) (CQuote "A")) (CQuote "B"))
  , ("let", Nil, CLet (CQuote "A") (CPair (var 0) (var 0)))
  , ("split a pair", Nil, CSplit (CQuote ("A" :. "B")) (CPair (var 1) (var 0)) (CQuote "No"))
  , ("split an atom", Nil, CSplit (CQuote "A") (var 0) (CQuote "No"))
  , ("split a function", Nil, CSplit identity (var 0) (CQuote "No"))
  , ("equal code", Nil, CEq identity identity (CQuote "Same") (CQuote "Different"))
  , ("different code", Nil, CEq identity (lam (CQuote "A")) (CQuote "Same") (CQuote "Different"))
  ]

tests :: TestTree
tests =
  testGroup
    "tactics"
    [ testGroup "evaluating by clauses agrees with the evaluator" $
        [testCase name (agrees env code) | (name, env, code) <- programs]
    , testCase "closed helpers are shared across proofs in the same logic" $ do
        let helper = remembered "helper" (fresh "x" >>= refl . Atom)
        case runWithLemmas Base mempty (named ["x"] helper) of
          Left _ -> assertFailure "first proof failed"
          Right (first, known) -> do
            first.concl @?= Equal "x" "x"
            case runWithLemmas Base known (remembered "helper" (failWith "rebuilt")) of
              Left _ -> assertFailure "lost the helper"
              Right (second, _) -> second.concl @?= first.concl
    , testCase "helpers cannot carry Markov into Base" $
        case runWithLemmas WithMarkov mempty (remembered "helper" (rule MarkovNil)) of
          Left _ -> assertFailure "Markov unavailable"
          Right (_, known) -> case runWithLemmas Base known (remembered "helper" (rule MarkovNil)) of
            Left _ -> pure ()
            Right _ -> assertFailure "reused Markov in Base"
    , testCase "helpers cannot capture assumptions or free variables" $
        mapM_ (\open -> case runTactic (remembered "helper" open) of
            Left _ -> pure ()
            Right _ -> assertFailure "cached an open proof")
          [assume Bot, refl (free "x")]
    , testCase "an index below the application depth proves nothing" $
        case runTactic (evaluate unaided [] Zero Nil (CApp identity (CQuote "A"))) of
          Left _ -> pure ()
          Right thm -> assertFailure (show thm.concl)
    , testCase "a quotation evaluates only to what it quotes" $ do
        let run = Eval (free "k") (free "r") (CQuote "A") (free "v")
            goal = Equal (free "v") "A"
        thm <- proved $ do
          evaluation <- named ["k", "r", "v"] (assume run)
          symex 0 [] [] [] goal [evaluation] trivially >>= impI run
        thm.hyps @?= mempty
        thm.concl @?= Imp run goal
    , testCase "a variable looks up its environment" $ do
        let run = Eval (free "k") ("A" :. "B" :. Nil) (var 1) (free "v")
            goal = Equal (free "v") "B"
        thm <- proved $ do
          evaluation <- named ["k", "v"] (assume run)
          symex 0 [] [] [] goal [evaluation] trivially >>= impI run
        thm.concl @?= Imp run goal
    , testCase "an atom is not a function" $ do
        let run = Eval (free "k") Nil (CApp (CQuote "A") (CQuote "B")) (free "v")
        thm <- proved $ do
          evaluation <- named ["k", "v"] (assume run)
          symex 1 [] [] [] Bot [evaluation] (\_ -> failWith "a case survived") >>= impI run
        thm.concl @?= Imp run Bot
    ]
