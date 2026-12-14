{-# OPTIONS --safe #-}

open import Shared.Semantics.Types using (Seed)

module Markov.Interpretation.Consistency (S : Seed) (Answer : Set) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (_∷_)
open import Data.List.Relation.Unary.All using (_∷_) renaming (All to Every)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)

open import Shared.Evaluation.Evaluation as Evaluation
open import Markov.Interpretation.Cover Answer
open import Markov.Kernel.Principle
open import Markov.Interpretation.Semantics S Answer
open import Markov.Interpretation.Soundness S Answer
open import Markov.Interpretation.Types S Answer using (Natural; module OfLevel)
open import Shared.Kernel.Rules as Rules using (_⊢_)
open import Shared.Kernel.Syntax as Syntax

private
  module L = OfLevel 0
  variable
    m p : Fm 0

  number : ∀ i → Natural (numeral i) (numeral i)
  number zero = Natural.zero
  number (suc i) = Natural.succ (number i)

  recover : ∀ {A : Set} c v → (A → Hit c v) → (Hit c v → A) →
    ((A → J ⊥) → J ⊥) → J A
  recover c v to from h = mapJ from (search c v λ k → run (h λ a → abort (k (to a))) ⊥-elim)

valid : Principle m → ∀ η → ⟦ m ⟧ η
valid nil-result η c = pure (recover c Nil
  (λ { (k , e) → depth k , numeric-run e })
  (λ { (i , e) → numeral i , e }))
valid raw η c = pure λ v → pure (recover c v
  (λ { (k , e) → depth k , numeric-run e })
  (λ { (i , e) → numeral i , e }))
valid numeric η c = pure λ v → pure (recover c v
  (λ { (k , _ , e) → depth k , numeric-run e })
  (λ { (i , e) → numeral i , (L.nat , number i) , e }))

with-markov : ∀ {g} → Principle m → (m ∷ g) ⊢ p → ∀ η → Every (λ h → ⟦ h ⟧ η) g → J (⟦ p ⟧ η)
with-markov ax d η hs = sound d η (valid ax η ∷ hs)
