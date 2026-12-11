-- | Proofs checked again, by a checker written in the language.
module Recheck
  ( recheck
  , answer
  ) where

import Data.List (sort)

import Encode qualified
import Kernel.Code
import Kernel.Eval (Stop, eval)
import Kernel.Thm (Proof)
import Kernel.Tree

-- | What the checker, a function of the language, answers for a proof
-- and the proofs it cites, within a step budget. Comparable with
-- 'Encode.verdict'.
recheck :: Int -> Tree -> Proof -> Either Stop Tree
recheck budget checker = answer budget checker . Encode.bundle

-- | The same for a tree, which need not be proofs. The hypotheses of a
-- proved sequent are sorted.
answer :: Int -> Tree -> Tree -> Either Stop Tree
answer budget checker encoded =
  sorted . fst <$> eval budget Nil (CApp (CQuote checker) (CQuote encoded))
  where
    sorted = \case
      "Proved" :. (unlist -> Just hyps) :. rest -> "Proved" :. list (sort hyps) :. rest
      other -> other
