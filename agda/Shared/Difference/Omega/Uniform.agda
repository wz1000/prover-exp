{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Uniform where

open import Shared.Difference.Omega.Programs using (Tree; size; short; listed)
open import Shared.Difference.Omega.Machine using (Test)
open import Shared.Difference.Omega.Correctness using (Names; Bounded; Correct)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Enumerate using (Event; Covers; enumerate)
open import Shared.Difference.Omega.Forward using (forward)
open import Shared.Difference.Omega.CompileBack public using (opens; specialize; compiled)
open import Data.List using (List; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; subst)

-- A finite batch for each test code, complexity bound and round.
batch : Tree → ℕ → ℕ → List (Maybe Event)
batch p k s = map (enumerate p k) (short s)

Hit : Tree → ℕ → (Tree → Set) → ℕ → Set
Hit p k E q = ∃ λ s → ∃ λ F → just (q , F) ∈ batch p k s × Contains E F

read : ∀ p k E q → Hit p k E q → Covers (enumerate p k) E q
read p k E q (s , F , emitted , seen) =
  let z , _ , eq = ∈-map⁻ (enumerate p k) {xs = short s} emitted
  in z , F , sym eq , seen

write : ∀ p k E q → Covers (enumerate p k) E q → Hit p k E q
write p k E q (z , F , hit , seen) =
  size z , F , subst (_∈ batch p k (size z)) hit
    (∈-map⁺ (enumerate p k) (listed (size z) z ≤-refl)) , seen

uniform : ∀ p k E t → Bounded k E →
  (∀ e → Names e E → Correct (Test p e) t) → Correct (Hit p k E) t
uniform p k E t bound valid =
  let minimum , missing = forward p k E t bound valid in
  (λ r hit least → minimum r (read p k E r hit) (λ q seen → least q (write p k E q seen))) ,
  (λ none → missing (λ q seen → none q (write p k E q seen)))
