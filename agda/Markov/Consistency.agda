{-# OPTIONS --safe #-}

module Markov.Consistency (Answer : Set) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (_∷_)
open import Data.List.Relation.Unary.All using (_∷_) renaming (All to Every)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)

open import Evaluation
open import Markov.Cover Answer
open import Markov.Principle
open import Markov.Semantics Answer
open import Markov.Soundness Answer
open import Markov.Types Answer using (Natural; module OfLevel)
open import Rules using (_⊢_)
open import Syntax

private
  module L = OfLevel 0
  variable
    m p : Fm 0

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

  number : ∀ i → Natural (numeral i) (numeral i)
  number zero = Natural.zero
  number (suc i) = Natural.succ (number i)

  recover : ∀ {A : Set} c v → (A → Hit c v) → (Hit c v → A) →
    ((A → J ⊥) → J ⊥) → J A
  recover c v to from h = mapJ from (search c v λ k → run (h λ a → abort (k (to a))) ⊥-elim)

valid : Principle m → ∀ η → ⟦ m ⟧ η
valid raw η c = pure λ v → pure (recover c v
  (λ { (k , e) → depth k , numeric-run e })
  (λ { (i , e) → numeral i , e }))
valid numeric η c = pure λ v → pure (recover c v
  (λ { (k , _ , e) → depth k , numeric-run e })
  (λ { (i , e) → numeral i , (L.nat , number i) , e }))

with-markov : ∀ {g} → Principle m → (m ∷ g) ⊢ p → ∀ η → Every (λ h → ⟦ h ⟧ η) g → J (⟦ p ⟧ η)
with-markov ax d η hs = sound d η (valid ax η ∷ hs)
