module MatrixSpec (tests) where

import Control.Monad (forM_)
import Data.Map.Strict qualified as Map
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))

import Kernel.Tree
import Recheck (answer)
import Script.Load (Loaded (..), load)
import Script.Run (Context (..))

-- Newest slot first. The three oldest fields are padding.
seed :: Int -> [Int]
seed h = replicate h (2*h + 5) ++ replicate (2*h + 3) 3

cut :: Int -> [Int] -> [Int]
cut _ [] = []
cut _ (3 : vs) = vs
cut h (w : vs) = zipWith copy [d-2,d-3..0] (drop 1 vs) ++ vs
  where
    d = w - 5
    copy t v = if v >= 5+h+t then v+d else v

-- Reconstruct each entry by following its parent to a previously decoded column.
matrix :: Int -> [Int] -> [[Int]]
matrix h = decode . drop 3 . reverse
  where
    k = 2*h
    decode = go []
    go cols [] = reverse cols
    go cols fields =
      let (block, rest) = splitAt k fields
          depth _ 3 = 0
          depth r v = 1 + (cols !! ((v - 5) `div` k - 1)) !! r
          col = zipWith depth [0..] (take h (block ++ repeat 3))
       in go (col : cols) rest

asTree :: [[Int]] -> Tree
asTree cols = list (map (list . map numeral . take height) (reverse cols))
  where
    height = maximum (0 : [j | col <- cols, (j, v) <- zip [1..] col, v > 0])

checkSlots :: Assertion
checkSlots = do
  checked <- load (fmap Just . Text.readFile) 10000000 "theories/Shared/Ordinals/matrices.px"
  driver <- either (assertFailure . Text.unpack) pure checked
  let raw xs i = answer 600000000 (driver.context.globals Map.! "matrixCut") (asTree xs :. numeral i)
  forM_ [2,4,6,8] $ \h -> do
    let k = 2*h
        path = takeWhile (not . null) (iterate (cut h) (seed h))
        small = takeWhile ((<= 16*k + 3) . length . snd) (zip [0 :: Int ..] path)
        larger = [(97, path !! 97) | h == 8]
    asTree (matrix h (seed h)) @?= list [list (replicate h (numeral 1)), list (replicate h Zero)]
    forM_ (small ++ larger) $ \(n, fields) -> case fields of
      w : _ | w /= 3 -> do
        let before = matrix h fields
            after = matrix h (cut h fields)
            width = length before - 1 + (w - 5) `div` k
            prefix = take width after
        case raw before 1 of
          Left e -> assertFailure (show (h, n, e))
          Right result -> assertBool (show (h, n)) (result == list [asTree prefix])
      _ -> pure ()

tests :: TestTree
tests = testGroup "matrix feedback"
  [ testCase "each slot rewrite contains the raw PX cut" checkSlots ]
