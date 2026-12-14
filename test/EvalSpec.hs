module EvalSpec (tests) where

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

import Kernel.Code
import Kernel.Eval
import Kernel.Tree

run :: Tree -> Either Stop (Tree, Int)
run = eval 1000 Nil

var :: Int -> Tree
var = CVar . numeral

-- | A function of one argument that captures nothing.
lam :: Tree -> Tree
lam = CLam (CQuote Nil)

identity :: Tree
identity = lam (var 0)

selfApply :: Tree
selfApply = lam (CApp (var 0) (var 0))

tests :: TestTree
tests =
  testGroup
    "eval"
    [ testCase "quote" $ run (CQuote "A") @?= Right ("A", 0)
    , testCase "pair" $
        run (CPair (CQuote "A") (CQuote "B")) @?= Right ("A" :. "B", 0)
    , testCase "application" $
        run (CApp identity (CQuote "A")) @?= Right ("A", 1)
    , testCase "quoted and bound arguments each cost one step" $ do
        let call = CApp identity
        eval 4 Nil (call (CQuote "X")) @?= Left Exhausted
        eval 4 ("X" :. Nil) (call (var 0)) @?= Left Exhausted
        eval 5 Nil (call (CQuote "X")) @?= Right ("X", 1)
        eval 5 ("X" :. Nil) (call (var 0)) @?= Right ("X", 1)
    , testCase "an unbound argument fails only after the function runs" $ do
        let call = CApp identity (var 0)
        eval 3 Nil call @?= Left Exhausted
        eval 4 Nil call @?= Left Stuck
        run (CApp (CApp selfApply selfApply) (var 0)) @?= Left Exhausted
    , testCase "depth counts nesting, not the number of applications" $
        run (CPair (CApp identity (CQuote "A")) (CApp identity (CQuote "B")))
          @?= Right ("A" :. "B", 1)
    , testCase "a comparison keeps the deeper operand's depth and charges both" $ do
        let once = CApp identity (CQuote "A")
            twice = CApp identity once
            program = CEq once twice (CQuote "Same") (CQuote "Different")
        eval 16 Nil program @?= Left Exhausted
        eval 17 Nil program @?= Right ("Same", 2)
    , testCase "a function is a closure over what it captured" $
        eval 1000 ("A" :. "B" :. Nil) (CLam (CPair (var 1) (CQuote Nil)) (var 0))
          @?= Right (Clo ("B" :. Nil) (var 0), 0)
    , testCase "captured variables follow the argument" $
        run (CApp (CApp (lam (CLam (CPair (var 0) (CQuote Nil)) (var 1))) (CQuote "A")) (CQuote "B"))
          @?= Right ("A", 2)
    , testCase "let" $
        run (CLet (CQuote "A") (CPair (var 0) (var 0))) @?= Right ("A" :. "A", 0)
    , testCase "split on a pair binds both halves" $
        run (CSplit (CQuote ("A" :. "B")) (CPair (var 1) (var 0)) (CQuote "No"))
          @?= Right ("B" :. "A", 0)
    , testCase "split on an atom" $
        run (CSplit (CQuote "A") (var 0) (CQuote "No")) @?= Right ("No", 0)
    , testCase "functions are compared as code" $
        run (CEq identity identity (CQuote "Same") (CQuote "Different"))
          @?= Right ("Same", 0)
    , testCase "different code is different" $
        run (CEq identity selfApply (CQuote "Same") (CQuote "Different"))
          @?= Right ("Different", 0)
    , testCase "a function can be taken apart" $
        run (CSplit identity (var 0) (CQuote "No")) @?= Right ("Clo", 0)
    , testCase "self-application diverges" $
        run (CApp selfApply selfApply) @?= Left Exhausted
    , testCase "applying an atom is stuck" $
        run (CApp (CQuote "A") (CQuote "B")) @?= Left Stuck
    , testCase "an unbound variable is stuck" $ run (var 0) @?= Left Stuck
    , testCase "a tree that is not code is stuck" $ run "A" @?= Left Stuck
    ]
