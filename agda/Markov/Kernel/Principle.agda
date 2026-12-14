{-# OPTIONS --safe #-}

module Markov.Kernel.Principle where

open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Conditional.Continuity.Continuity as Continuity using (markov-for-evaluation) public
open import Data.Nat using (ℕ; zero; suc)
open import Shared.Evaluation.Evaluation as Evaluation
import Shared.Kernel.Syntax as S
open S using (Tree; atom; _∙_; numeral)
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

depth : Tree → ℕ
depth (atom s) = zero
depth (a ∙ b) = suc (depth b)

numeric-run : ∀ {k r c v} → Evalᵣ k r c v → Evalᵣ (numeral (depth k)) r c v
numeric-run var-here = var-here
numeric-run (var-there p) = var-there (numeric-run p)
numeric-run quote′ = quote′
numeric-run (pair p q) = pair (numeric-run p) (numeric-run q)
numeric-run (lam p) = lam (numeric-run p)
numeric-run (app p q r) = app (numeric-run p) (numeric-run q) (numeric-run r)
numeric-run (let′ p q) = let′ (numeric-run p) (numeric-run q)
numeric-run (split-pair p q) = split-pair (numeric-run p) (numeric-run q)
numeric-run (split-atom p h q) = split-atom (numeric-run p) h (numeric-run q)
numeric-run (eq-same p q r) = eq-same (numeric-run p) (numeric-run q) (numeric-run r)
numeric-run (eq-different p q ne r) = eq-different (numeric-run p) (numeric-run q) ne (numeric-run r)
