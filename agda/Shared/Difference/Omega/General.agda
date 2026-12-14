{-# OPTIONS --safe #-}

-- The uniform translation at level ω in finite rounds, for every numbering
-- with the interface of Numbering.
open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.General (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.Programs as P using ()
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Enumerate N public using (Event; Stream; Covers; enumerate)
open import Shared.Difference.Omega.Forward N using (forward)
open import Data.List using (List; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; subst)

-- For each bound and round, finitely many ranks with finite demands.
Rounds = ℕ → ℕ → List (Maybe Event)

Hit : Rounds → ℕ → Point → ℕ → Set
Hit V k E q = ∃ λ s → ∃ λ F → just (q , F) ∈ V k s × Contains E F

-- Round s tries every certificate of size at most s.
batch : Code → Rounds
batch p k s = map (enumerate p k) (P.short s)

read : ∀ p k E q → Hit (batch p) k E q → Covers (enumerate p k) E q
read p k E q (s , F , emitted , seen) =
  let z , _ , eq = ∈-map⁻ (enumerate p k) {xs = P.short s} emitted
  in z , F , sym eq , seen

write : ∀ p k E q → Covers (enumerate p k) E q → Hit (batch p) k E q
write p k E q (z , F , hit , seen) =
  P.size z , F , subst (_∈ batch p k (P.size z)) hit
    (∈-map⁺ (enumerate p k) (P.listed (P.size z) z ≤-refl)) , seen

uniform : ∀ p k E t → Bounded k E →
  (∀ e → Names e E → Correct (Test p e) t) → Correct (Hit (batch p) k E) t
uniform p k E t bound valid =
  let minimum , missing = forward p k E t bound valid in
  (λ r hit least → minimum r (read p k E r hit) (λ q seen → least q (write p k E q seen))) ,
  (λ none → missing (λ q seen → none q (write p k E q seen)))
