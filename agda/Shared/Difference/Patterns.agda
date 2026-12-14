{-# OPTIONS --safe #-}

module Shared.Difference.Patterns where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.PowerBlock using (module Extend)
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec)

record Patterns (S R : Set) (test : (S → R → Set) → R → Set) : Set₁ where
  field
    Pattern : Set
    slots : Pattern → Shape
    key : ∀ p → ⟦ slots p ⟧ → S
    request : ∀ p → ⟦ slots p ⟧ → R
    result : Pattern → R

  Accepts : (S → R → Set) → Pattern → Set
  Accepts P p = ∀ j → P (key p j) (request p j)

  field
    read : ∀ P r → test P r → ∃ λ p → result p ≡ r × Accepts P p
    write : ∀ P p → Accepts P p → test P (result p)

module Build {c n : ℕ} where
  open Codes c n

  Plans : Code → Set₁
  Plans L = Patterns ⟦ Code.shape L ⟧ (Code.Rank L) (Code.Test L)

  none : Plans empty
  none = record
    { Pattern = ⊥
    ; slots = λ ()
    ; key = λ ()
    ; request = λ ()
    ; result = λ ()
    ; read = λ _ ()
    ; write = λ _ ()
    }

  module Above (L : Code) (ps : Plans L) (B : Set) (_<_ : B → B → Set) (colour : B → Colour)
    (a : Shape) (pick : ⟦ a ⟧ → B → Index)
    (score : (⟦ a ⊗ Code.shape L ⟧ → Code.Rank L ⊎ B) → B) where
    open Layer L B _<_ colour a pick score hiding (read)
    module Old = Patterns ps

    Plan = (⟦ a ⟧ × Old.Pattern) ⊎ (Key → R)

    slots : Plan → Shape
    slots (inj₁ (_ , p)) = Old.slots p
    slots (inj₂ _) = a ⊗ Code.shape L

    key : ∀ p → ⟦ slots p ⟧ → Key
    key (inj₁ (i , p)) j = i , Old.key p j
    key (inj₂ _) j = j

    request : ∀ p → ⟦ slots p ⟧ → R
    request (inj₁ (_ , p)) j = inj₁ (Old.request p j)
    request (inj₂ f) j = f j

    result : Plan → R
    result (inj₁ (_ , p)) = inj₁ (Old.result p)
    result (inj₂ f) = inj₂ (score f)

    read : ∀ P r → test P r → ∃ λ p → result p ≡ r × (∀ j → P (key p j) (request p j))
    read P (inj₁ r) (i , hit) with Old.read (below P i) r hit
    ... | p , refl , ok = inj₁ (i , p) , refl , ok
    read P (inj₂ _) (f , ok , refl) = inj₂ f , refl , ok

    write : ∀ P p → (∀ j → P (key p j) (request p j)) → test P (result p)
    write P (inj₁ (i , p)) ok = i , Old.write (below P i) p ok
    write P (inj₂ f) ok = f , ok , refl

    plans : Patterns Key R test
    plans = record
      { Pattern = Plan
      ; slots = slots
      ; key = key
      ; request = request
      ; result = result
      ; read = read
      ; write = write
      }

  singleton : ∀ L → Plans L → ∀ b → Plans (single L b)
  singleton L ps b =
    Above.plans L ps ⊤ (λ _ _ → ⊥) (λ _ → b) (axis n) (λ i _ → i) (λ _ → tt)

  power : ∀ L → Plans L → (E : Set) (_≺_ : E → E → Set) (_≟_ : (e f : E) → Dec (e ≡ f)) →
    Plans (Extend.power L E _≺_ _≟_)
  power L ps E _≺_ _≟_ =
    Above.plans L ps Rank _◁_ colour probes (λ p r → source p (colour r)) score
    where
      open Power E _≺_ _≟_
      open Vote c n (Code.shape L)
      open Extend L E _≺_ _≟_ using (score)
