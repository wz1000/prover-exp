{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Correctness where

open import Shared.Difference.Examples using (module Binary)
open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Omega.Traces
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.List using ([]; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _<_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (≤⇒≯)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open Power ⊥ (λ ()) (λ ()) using (low; high)

Point = Tree → Set

Names : Tree → Point → Set
Names e E = (∀ x → W e x → E x) × (∀ x → E x → W e x)

Bounded : ℕ → Point → Set
Bounded k E = ∃ λ e → size e ≤ k × Names e E

Correct : (ℕ → Set) → Fin 2 → Set
Correct H t = (∀ r → H r → (∀ q → H q → q < r → ⊥) → r mod 2 ≡ t) ×
  ((∀ q → H q → ⊥) → Fin.zero ≡ t)

module Verification (p : Tree) (n : ℕ) (candidate : Fin n → Tree) (E : Point) where
  open Simulation p n candidate
  open Binary n using (module Omega)

  module At (d : Fin n) (t : Fin 2) where
    module R = Omega.Run out E (λ i → grows (candidate i)) rank start step d t
    module O = Stages.Point E (λ i → grows (candidate i)) start step d t

    emitted : ∀ s j x → R.At.emit s j x → W (index s) x
    emitted s j x seen = suc j , ∈-++⁺ˡ (subst (x ∈_) (sym (dispatched s j)) seen)

    exhaustive : ∀ s x → W (index s) x → ∃ λ j → R.At.emit s j x
    exhaustive s x named with appears (index s) x named
    ... | j , seen = j , subst (x ∈_) (dispatched s j) seen

    I : Tree → L.Rank → Set
    I e r = Test p e (number r)

    real : ∀ s j r → rank s j ≡ inj₁ r → I (index s) r
    real s j r eq with best p (index s) j in b | eq
    ... | just q | refl = genuine (index s) j q b

    fair : ∀ s r → I (index s) r → ∃ λ j → ∀ l → j ≤ l → T._≺_ (inj₁ r) (rank s l) → ⊥
    fair s (inj₂ ([] , q)) hit with bound (index s) q hit
    ... | j , after = j , later
      where
        later : ∀ l → j ≤ l → T._≺_ (inj₁ (finite q)) (rank s l) → ⊥
        later l le with best p (index s) l | after l le
        ... | nothing | ()
        ... | just m | small = λ { (low _ lt) → ≤⇒≯ small lt }

    module Indices = R.Indices index W I emitted exhaustive real fair

    module Prove (actual : Names (candidate d) E)
      (valid : ∀ e → Names e E → Correct (Test p e) t) where

      on-hit : ∀ e → Names e E → ∀ r → I e r →
        (∀ q → I e q → L._≺_ q r → ⊥) → L.label r ≡ t
      on-hit e name (inj₂ ([] , r)) hit least = correct r hit
        (λ q found lt → least (finite q) found (low (λ ()) lt))
        where correct = proj₁ (valid e name)

      on-miss : ∀ e → Names e E → (∀ q → I e q → ⊥) → Fin.zero ≡ t
      on-miss e name none = proj₂ (valid e name) (λ q → none (finite q))

      module Classifier = Indices.Classifier on-hit on-miss
      module Theorem = Classifier.Result
        ((λ {j} {x} seen → proj₁ actual x (j , seen)) ,
         (λ {x} → proj₂ actual x))

module Slice (p : Tree) (k : ℕ) (E : Point) = Verification p (length (short k)) (lookup (short k)) E
