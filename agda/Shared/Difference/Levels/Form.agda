{-# OPTIONS --safe #-}

-- What the translation asks of a presentation: a normal form. For every
-- number n of candidates, a block code (a finite stack of singletons and
-- powers of ω, as built by Blocks and PowerBlock) with its search; every rank
-- carried to a rank of the code keeping and reflecting the order and keeping
-- the colour; every rank of the code carried back keeping the strict order
-- and the colour; and the candidate a strategy copies at a rank depending only
-- on the slot of the rank, which the switching procedure computes.
open import Shared.Difference.Levels.Presentation using (Presentation)

module Shared.Difference.Levels.Form (P : Presentation) where

open Presentation P
open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite using (⟦_⟧)
open import Shared.Difference.Levels.Search using (module Searches)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)

record At {m : ℕ} (slot : Rank → Fin m) (n : ℕ) : Set₁ where
  open Codes 1 n
  field
    code : Code
    search : Searches.Search n code
  open Code code using () renaming
    (Rank to Ranks; _≺_ to _≺ᶜ_; label to labelᶜ; shape to shapeᶜ; source to sourceᶜ)
  field
    up : Rank → Ranks
    down : Ranks → Rank
    up-mono : ∀ {r q} → r < q → up r ≺ᶜ up q
    up-reflects : ∀ {r q} → up r ≺ᶜ up q → r < q
    down-mono : ∀ {r q} → r ≺ᶜ q → down r < down q
    up-label : ∀ r → labelᶜ (up r) ≡ colour r
    down-label : ∀ r → colour (down r) ≡ labelᶜ r
    choose : ⟦ shapeᶜ ⟧ → Fin m → Fin n
    chosen : ∀ s r → sourceᶜ s (up r) ≡ choose s (slot r)

record Normal : Set₁ where
  field
    slots : ℕ
    slot : Rank → Fin slots
    at : ∀ n → At slot n
