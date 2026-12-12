{-# OPTIONS --safe #-}

open import Data.Nat using (ℕ; zero; suc)

open import Syntax

-- What a predicate unfolds to means what its clauses do, where each slot
-- is the argument it stands for.
module Unfolding
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℕ → Tree → Tree → Set)
  (Memberᴹ : ℕ → Tree → Tree → Tree → Set)
  where

open import Data.List using (List; []; _∷_; map)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Definition
open import Names
open import Semantics Evalᴹ Typeᴹ Memberᴹ

private
  nthᵗ : List Tree → ℕ → Tree → Tree
  nthᵗ [] i otherwise = otherwise
  nthᵗ (v ∷ vs) zero otherwise = v
  nthᵗ (v ∷ vs) (suc i) otherwise = nthᵗ vs i otherwise

-- The arguments for the slots.
fill : List Tree → Env 0 → Env 0
fill vs η (free (slot i)) = nthᵗ vs i (η (free (slot i)))
fill vs η (free (named x)) = η (free (named x))

private
  nth-sem :
    ∀ (actual : List (Tm 0)) i otherwise (η : Env 0)
    → ⟦ nth actual i otherwise ⟧ᵗ η ≡ nthᵗ (⟦ actual ⟧ˢ η) i (⟦ otherwise ⟧ᵗ η)
  nth-sem [] i otherwise η = refl
  nth-sem (t ∷ ts) zero otherwise η = refl
  nth-sem (t ∷ ts) (suc i) otherwise η = nth-sem ts i otherwise η

  place-sem : ∀ actual (η : Env 0) x → ⟦ place actual x ⟧ᵗ η ≡ fill (⟦ actual ⟧ˢ η) η x
  place-sem actual η (free (slot i)) = nth-sem actual i (var (free (slot i))) η
  place-sem actual η (free (named x)) = refl

-- The clauses of the predicate, as one formula with the slots free.
body : Pred → Fm 0
body p = fold1 Or (map disjunct (clauses p))

unfold-sem : ∀ p actual (η : Env 0) → ⟦ unfold p actual ⟧ η ↔ ⟦ body p ⟧ (fill (⟦ actual ⟧ˢ η) η)
unfold-sem p actual η =
  (λ h → proj₁ (ext (body p) (place-sem actual η)) (proj₁ (subst-sem (place actual) (body p) η) h))
    , (λ h → proj₂ (subst-sem (place actual) (body p) η) (proj₂ (ext (body p) (place-sem actual η)) h))
