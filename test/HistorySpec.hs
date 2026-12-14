module HistorySpec (check) where

import Data.Bits (testBit)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Test.Tasty.HUnit (Assertion, assertFailure, (@?=))

import Kernel.Code
import Kernel.Eval
import Kernel.Tree
import Script.Load (Loaded (..), loadSource)
import Script.Run (Context (..))

newtype HF = HF (Set HF) deriving stock (Eq, Ord)

set :: [HF] -> HF
set = HF . Set.fromList

closure :: HF -> Set HF
closure s@(HF xs) = Set.insert s (Set.unions (map closure (Set.toList xs)))

-- Quantify over a transitive domain containing every assigned set.
holds :: Map Tree HF -> Tree -> Bool
holds assignment = go assignment
  where
    domain = Set.unions (map closure (Map.elems assignment))
    one = list [Nil]
    go _ Nil = False
    go env (tag :. l :. r)
      | tag == Nil = let HF xs = env Map.! r in Set.member (env Map.! l) xs
      | tag == one = not (go env l) || go env r
      | tag == list [one] = all (\v -> go (Map.insert l v env) r) domain
    go _ _ = error "invalid formula"

check :: Text.Text -> Assertion
check src = do
  Loaded {context = ctx} <- either (assertFailure . Text.unpack) pure (loadSource 10000000 "source" src)
  let get = (ctx.globals Map.!)
      ceilingAt :: Int -> Tree
      ceilingAt n = case eval 10000000 Nil (CApp (CQuote (get "ceiling")) (CQuote (list (replicate n Nil)))) of
        Right (f, _) -> f
        Left reason -> error (show reason)
      digits Nil = []
      digits (d :. ds) = (d /= Nil) : digits ds
      digits _ = error "invalid width"
      colours Nil = []
      colours ds@(_ :. rest) = (list [Nil] :. ds) : colours rest
      colours _ = error "invalid colour"
      width = get "width"
      names = reverse (colours width)
      ordinal n = set [ordinal i | i <- [0 .. n - 1 :: Int]]
      l = ordinal 1
      r = ordinal 2
      qa = ordinal 3
      qb = ordinal 4
      -- A0 writes one and goes right to B. B0 returns left to A. A1 halts.
      trace :: Bool -> Int -> Map Tree HF
      trace ink code =
        let start = set [qa]
            mid = set ([qb, start] ++ [l | ink])
            end = set ([qa, start, mid] ++ [l | ink])
            headAt = set [set [start, l], set [mid, r], set [end, l]]
         in Map.fromList $
              [(get "cells", set [l, r]), (get "states", set [qa, qb])
              , (get "times", set [start, mid, end]), (get "last", end)
              , (get "heads", headAt), (get "rights", set [start])
              , (get "writes", set [start | ink])]
              ++ [(v, set [qb | testBit code i]) | (i, v) <- zip [0 ..] names]
      valid = trace True 3381
      tooShort = ceilingAt 2
  foldl' (\acc b -> 2 * acc + fromEnum b) 0 (digits width) @?= 3382
  holds valid tooShort @?= False
  holds valid (ceilingAt 3) @?= True
  holds (trace True 3382) tooShort @?= True
  holds (trace True 0) tooShort @?= True
  holds (trace False 3381) tooShort @?= True
  mapM_ (\v -> holds (Map.insert (get v) (set []) valid) tooShort @?= True)
    ["writes", "rights", "heads"]
