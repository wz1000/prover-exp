{-# OPTIONS --safe #-}

open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; zero; suc)

open import Shared.Kernel.Syntax as Syntax

-- What a predicate unfolds to means that one of its clauses holds, where
-- each slot is the argument it stands for.
module Shared.Semantics.Unfolding
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℤ → Tree → Tree → Set)
  (Memberᴹ : ℤ → Tree → Tree → Tree → Set)
  where

open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (map⁺; map⁻)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Kernel.Definition as Definition
open import Shared.Kernel.Names as Names
open import Shared.Semantics.Semantics Evalᴹ Typeᴹ Memberᴹ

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

private
  either→ : ∀ ps (ρ : Env 0) → ⟦ fold1 Or ps ⟧ ρ → Any (λ p → ⟦ p ⟧ ρ) ps
  either→ (p ∷ []) ρ h = here h
  either→ (p ∷ q ∷ ps) ρ (inj₁ h) = here h
  either→ (p ∷ q ∷ ps) ρ (inj₂ h) = there (either→ (q ∷ ps) ρ h)

  either← : ∀ ps (ρ : Env 0) → Any (λ p → ⟦ p ⟧ ρ) ps → ⟦ fold1 Or ps ⟧ ρ
  either← (p ∷ []) ρ (here h) = h
  either← (p ∷ q ∷ ps) ρ (here h) = inj₁ h
  either← (p ∷ q ∷ ps) ρ (there h) = inj₂ (either← (q ∷ ps) ρ h)

-- One of the clauses holds.
Some : List Clause → Env 0 → Set
Some cs ρ = Any (λ c → ⟦ disjunct c ⟧ ρ) cs

table : List Clause → List (Tm 0) → Fm 0
table cs actual = subst (place actual) (fold1 Or (map disjunct cs))

table-sem : ∀ cs actual (η : Env 0) → ⟦ table cs actual ⟧ η ↔ Some cs (fill (⟦ actual ⟧ˢ η) η)
table-sem cs actual η =
  (λ h → map⁻ (either→ _ ρ (proj₁ (ext body (place-sem actual η)) (proj₁ (subst-sem (place actual) body η) h))))
    , (λ h → proj₂ (subst-sem (place actual) body η) (proj₂ (ext body (place-sem actual η)) (either← _ ρ (map⁺ h))))
  where
    ρ = fill (⟦ actual ⟧ˢ η) η
    body = fold1 Or (map disjunct cs)

unfold-sem : ∀ p actual (η : Env 0) → ⟦ unfold p actual ⟧ η ↔ Some (clauses p) (fill (⟦ actual ⟧ˢ η) η)
unfold-sem p = table-sem (clauses p)

-- The clause that holds, by its place in the list.
pattern c₀ h = here h
pattern c₁ h = there (c₀ h)
pattern c₂ h = there (c₁ h)
pattern c₃ h = there (c₂ h)
pattern c₄ h = there (c₃ h)
pattern c₅ h = there (c₄ h)
pattern c₆ h = there (c₅ h)
pattern c₇ h = there (c₆ h)
pattern c₈ h = there (c₇ h)
pattern c₉ h = there (c₈ h)
pattern c₁₀ h = there (c₉ h)
