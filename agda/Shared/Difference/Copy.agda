{-# OPTIONS --safe #-}

module Shared.Difference.Copy where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′; ≤-<-connex; ≤-pred; m≤n⇒m<n∨m≡n; m≤m+n; m≤n+m)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans)

-- The stage procedure may run at a different speed from its fixed point.
module Trace {I R X C : Set}
  (_≺_ : R → R → Set) (colour : R → C) (answer : C)
  (rank : ℕ → R) (source : R → I) (out : I → ℕ → X → Set) (E : X → Set)
  (grows : ∀ i {s t x} → s ≤ t → out i s x → out i t x)
  (step : ∀ s → rank (suc s) ≡ rank s ⊎ rank (suc s) ≺ rank s)
  where

  Names : (ℕ → X → Set) → Set
  Names f = (∀ {s x} → f s x → E x) × (∀ {x} → E x → ∃ λ s → f s x)

  emit : ℕ → X → Set
  emit s = out (source (rank s)) s

  Compatible : ℕ → Set
  Compatible s = ∀ {t x} → t < s → emit t x → E x

  Record : ℕ → Set
  Record zero = Compatible zero
  Record (suc t) = Compatible (suc t) × rank (suc t) ≺ rank t

  Correct : Set
  Correct = Names emit → ∀ s → (∀ t → s ≤ t → rank t ≡ rank s) → colour (rank s) ≡ answer

  forced : Correct → ∀ s → Compatible s → Names (out (source (rank s))) →
    (∀ t → Record t → rank t ≺ rank s → ⊥) → colour (rank s) ≡ answer
  forced correct s before (sound , covers) least = correct (only , all) s stable
    where
      walk : ∀ {t} → s ≤′ t → Compatible t × rank t ≡ rank s
      walk ≤′-refl = before , refl
      walk {suc t} (≤′-step p) with walk p | step t
      ... | prefix , eq | movement = continue movement
        where
          safe : Compatible (suc t)
          safe {j} {x} lt seen with m≤n⇒m<n∨m≡n (≤-pred lt)
          ... | inj₁ smaller = prefix smaller seen
          ... | inj₂ refl = sound (subst (λ r → out (source r) t x) eq seen)

          continue : rank (suc t) ≡ rank t ⊎ rank (suc t) ≺ rank t →
            Compatible (suc t) × rank (suc t) ≡ rank s
          continue (inj₁ same) = safe , trans same eq
          continue (inj₂ drop) = ⊥-elim (least (suc t) (safe , drop) (subst (rank (suc t) ≺_) eq drop))

      stable : ∀ t → s ≤ t → rank t ≡ rank s
      stable t p = proj₂ (walk (≤⇒≤′ p))

      only : ∀ {t x} → emit t x → E x
      only {t} {x} seen with ≤-<-connex s t
      ... | inj₁ p = sound (subst (λ r → out (source r) t x) (stable t p) seen)
      ... | inj₂ p = before p seen

      all : ∀ {x} → E x → ∃ λ t → emit t x
      all {x} belongs with covers belongs
      ... | j , seen = s + j , subst (λ r → out (source r) (s + j) x)
        (Relation.Binary.PropositionalEquality.sym (stable (s + j) (m≤m+n s j)))
        (grows _ (m≤n+m j s) seen)
