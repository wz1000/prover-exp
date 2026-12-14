{-# OPTIONS --safe #-}

module Shared.Evaluation.Depth where

open import Data.Nat using (ℕ; zero; suc)
open import Shared.Evaluation.Evaluation
open import Shared.Kernel.Syntax using (Tree; atom; _∙_; numeral)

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
