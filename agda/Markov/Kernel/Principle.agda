{-# OPTIONS --safe #-}

module Markov.Kernel.Principle where

open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Conditional.Continuity.Continuity as Continuity using (markov-for-evaluation) public
open import Shared.Evaluation.Depth public
import Shared.Kernel.Syntax as S
open import Shared.Kernel.Rules as Rules using (markovNil)

-- The unrestricted depth version uses no type predicates.
raw-markov : S.Fm 0
raw-markov = S.All (S.All (S.Imp (S.Imp (S.Imp w S.Bot) S.Bot) w))
  where
    w : S.Fm 2
    w = S.Ex (S.Eval (S.var (S.bound 0F)) S.Nil (S.var (S.bound 2F)) (S.var (S.bound 1F)))

data Principle : S.Fm 0 → Set where
  nil-result : Principle markovNil
  raw : Principle raw-markov
  numeric : Principle markov-for-evaluation
