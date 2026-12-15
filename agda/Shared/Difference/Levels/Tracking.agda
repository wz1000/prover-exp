{-# OPTIONS --safe #-}

-- What the translation asks of index tests at level α and of the numbering:
-- a reading of the least rank a test has reported for an index by each stage,
-- which settles below every report, and the recursion theorem with
-- parameters for the procedure that copies, at each stage, the source a
-- finite table assigns to the slot of the least rank its own index has had.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Levels.Presentation using (Presentation)

module Shared.Difference.Levels.Tracking (N : Numbering) (P : Presentation) where

open Numbering N
open Presentation P
open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _≤_)
open import Data.Product using (∃; _×_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

-- A strictly lower optional rank; no rank lies above every rank.
Lower : Maybe Rank → Maybe Rank → Set
Lower (just r) (just q) = r < q
Lower (just r) nothing = ⊤
Lower nothing _ = ⊥

slotOf : ∀ {m} → (Rank → Fin m) → Maybe Rank → Fin (suc m)
slotOf slot nothing = zero
slotOf slot (just r) = suc (slot r)

record Tracking {m : ℕ} (slot : Rank → Fin m) : Set₁ where
  field
    Tester : Set
    -- e ∈ I_β for the test p.
    Hits : Tester → Code → Rank → Set
    track : Tester → Code → ℕ → Maybe Rank
    start : ∀ p e → track p e 0 ≡ nothing
    step : ∀ p e s → track p e (suc s) ≡ track p e s ⊎ Lower (track p e (suc s)) (track p e s)
    genuine : ∀ p e s r → track p e s ≡ just r → Hits p e r
    settles : ∀ p e r → Hits p e r →
      ∃ λ s → ∀ t → s ≤ t → ∃ λ q → track p e t ≡ just q × ¬ (r < q)
    fix : Tester → (Fin (suc m) → Code) → Code
    fixed : ∀ p τ x → let e = fix p τ in
      (W e x → ∃ λ s → x ∈ history (τ (slotOf slot (track p e s))) s) ×
      ((∃ λ s → x ∈ history (τ (slotOf slot (track p e s))) s) → W e x)
