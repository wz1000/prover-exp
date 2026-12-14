{-# OPTIONS --safe #-}

open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Forward (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.Programs using (locate)
open import Shared.Difference.Omega.Correctness N
open import Shared.Difference.Omega.Enumerate N
open import Shared.Difference.Omega.Traces N
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.List using ([]; lookup; length)
open import Data.Nat using (ℕ; _<_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open Power ⊥ (λ ()) (λ ()) using (low)

module Proof (p : Code) (n : ℕ) (candidate : Fin n → Code) (E : Point) (d : Fin n) (t : Fin 2)
  (actual : Names (candidate d) E) (valid : ∀ e → Names e E → Correct (Test p e) t) where
  open Simulation p n candidate
  module A = Verification.At p n candidate E d t
  module C = A.Prove.Theorem actual valid
  module Events = Output p n candidate
  module EventAt = Events.Point E

  sound : ∀ q → Covers Events.emit E q → A.R.Hit (finite q)
  sound q hit = let w , eq , ok , seen = EventAt.sound q hit
                in subst A.R.Hit eq (A.O.from-open w ok seen)

  complete : ∀ q → A.R.Hit (finite q) → Covers Events.emit E q
  complete q hit = EventAt.complete q (A.O.to-open (finite q) hit)

  correct : Correct (Covers Events.emit E) t
  correct = minimum , missing
    where
      minimum : ∀ r → Covers Events.emit E r →
        (∀ q → Covers Events.emit E q → q < r → ⊥) → r mod 2 ≡ t
      minimum r hit least = C.least-hit (finite r) (sound r hit)
        λ { (inj₂ ([] , q)) found (low _ lt) → least q (complete q found) lt }

      missing : (∀ q → Covers Events.emit E q → ⊥) → Fin.zero ≡ t
      missing none = C.no-hit λ { (inj₂ ([] , q)) found → none q (complete q found) }

forward : ∀ p k E t → Bounded k E →
  (∀ e → Names e E → Correct (Test p e) t) → Correct (Covers (enumerate p k) E) t
forward p k E t (e , small , names) valid =
  let d , eq = locate (listed k e small)
  in Proof.correct p (length (upto k)) (lookup (upto k)) E d t
    (subst (λ x → Names x E) (sym eq) names) valid
