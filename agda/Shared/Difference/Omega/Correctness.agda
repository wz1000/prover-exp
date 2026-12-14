{-# OPTIONS --safe #-}

open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Correctness (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Examples using (module Binary)
open import Shared.Difference.Omega.Traces N
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.List using ([]; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _<_)
open import Data.Nat.Properties using (≤⇒≯)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open Power ⊥ (λ ()) (λ ()) using (low; high)

module Verification (p : Code) (n : ℕ) (candidate : Fin n → Code) (E : Point) where
  open Simulation p n candidate
  open Binary n using (module Omega)

  module At (d : Fin n) (t : Fin 2) where
    module R = Omega.Run out E (λ i → grows (candidate i)) rank start step d t
    module O = Stages.Point E (λ i → grows (candidate i)) start step d t

    emitted : ∀ s j x → R.At.emit s j x → W (index s) x
    emitted (a , (Fin.zero , i , k) , z) j x seen =
      proj₂ (fixed p (candidate a) (candidate i) (candidate k) x)
        (j , subst (λ c → x ∈ history c j) (sym (assigned a i k z (best p e j))) seen)
      where e = fix p (candidate a) (candidate i) (candidate k)

    exhaustive : ∀ s x → W (index s) x → ∃ λ j → R.At.emit s j x
    exhaustive (a , (Fin.zero , i , k) , z) x named
      with proj₁ (fixed p (candidate a) (candidate i) (candidate k) x) named
    ... | j , seen = j , subst (λ c → x ∈ history c j) (assigned a i k z (best p e j)) seen
      where e = fix p (candidate a) (candidate i) (candidate k)

    I : Code → L.Rank → Set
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

module Slice (p : Code) (k : ℕ) (E : Point) = Verification p (length (upto k)) (lookup (upto k)) E
