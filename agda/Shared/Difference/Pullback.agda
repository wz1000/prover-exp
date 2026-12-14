{-# OPTIONS --safe #-}

module Shared.Difference.Pullback where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module FromBound {I R C X : Set} (_<_ : R → R → Set) (colour : R → C) (default : C)
  (length : I → ℕ) (out : I → ℕ → X → Set)
  (basis : ℕ → R → X → Set) where

  Open : ℕ → (X → Set) → R → Set
  Open k E r = ∃ λ x → basis k r x × E x

  Test : I → R → Set
  Test e r = ∃ λ x → basis (length e) r x × (∃ λ s → out e s x)

  Names : I → (X → Set) → Set
  Names e E = (∀ s x → out e s x → E x) × (∀ x → E x → ∃ λ s → out e s x)

  Correct : (R → Set) → C → Set
  Correct P t = (∀ r → P r → (∀ q → P q → q < r → ⊥) → colour r ≡ t) ×
    ((∀ r → P r → ⊥) → default ≡ t)

  module Point (E : X → Set) (answer : C) (bounded : ℕ → Set)
    (bound : ∀ e → Names e E → bounded (length e))
    (correct : ∀ k → bounded k → Correct (Open k E) answer) where

    pullback : ∀ e → Names e E → Correct (Test e) answer
    pullback e names@(safe , all) with correct (length e) (bound e names)
    ... | least , missing =
      (λ r hit minimal → least r (forward r hit) (λ q seen → minimal q (back q seen))) ,
      (λ none → missing λ r seen → none r (back r seen))
      where
        forward : ∀ r → Test e r → Open (length e) E r
        forward r (x , member , s , seen) = x , member , safe s x seen

        back : ∀ r → Open (length e) E r → Test e r
        back r (x , member , seen) = x , member , all x seen
