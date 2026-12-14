{-# OPTIONS --safe #-}

module Shared.Difference.Finite where

open import Data.Fin using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_)
import Data.Product.Properties as Pair
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec; yes; no; ¬_)

infixr 4 _⊗_
data Shape : Set where
  axis : ℕ → Shape
  _⊗_ : Shape → Shape → Shape

⟦_⟧ : Shape → Set
⟦ axis n ⟧ = Fin n
⟦ a ⊗ b ⟧ = ⟦ a ⟧ × ⟦ b ⟧

equal : (s : Shape) → (i j : ⟦ s ⟧) → Dec (i ≡ j)
equal (axis n) = Fin._≟_
equal (a ⊗ b) = Pair.≡-dec (equal a) (equal b)

some? : (s : Shape) {P : ⟦ s ⟧ → Set} → (∀ i → Dec (P i)) → Dec (∃ P)
some? (axis n) = Fin.any?
some? (a ⊗ b) {P} p with some? a (λ i → some? b {λ j → P (i , j)} (λ j → p (i , j)))
... | yes (i , j , x) = yes ((i , j) , x)
... | no none = no λ { ((i , j) , x) → none (i , j , x) }

shiftFin : ∀ {n} {P : Fin n → Set} → (∀ i → ¬ ¬ P i) → ¬ ¬ (∀ i → P i)
shiftFin {0} p k = k λ ()
shiftFin {ℕ.suc n} {P} p k = p zero λ x →
  shiftFin {n} {λ i → P (suc i)} (λ i → p (suc i)) λ xs →
    k λ { zero → x ; (suc i) → xs i }

shift : (s : Shape) {P : ⟦ s ⟧ → Set} → (∀ i → ¬ ¬ P i) → ¬ ¬ (∀ i → P i)
shift (axis n) = shiftFin
shift (a ⊗ b) {P} p k =
  shift a {λ i → ∀ j → P (i , j)}
    (λ i → shift b {λ j → P (i , j)} (λ j → p (i , j)))
    (λ f → k λ { (i , j) → f i j })
