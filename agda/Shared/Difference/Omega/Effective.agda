{-# OPTIONS --safe #-}

-- The reverse translation given by codes: a family of opens read from a
-- code, and the index test read off that family given as a code computed
-- from the family's code. With it the code hypothesis of Classes.coincide
-- is discharged for every family given by a code.
open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Effective (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Classes N
open import Shared.Difference.Omega.Reverse N using (probe)
open import Shared.Difference.Omega.Enumerate N using (enumerate)
open import Shared.Difference.Omega.Levels using (Classical)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)

record Effective : Set where
  field
    opens : Code → Opens
    backward : Code → Code
    backs : ∀ u → Represents (backward u) (probe (demands (opens u)))

module Coded (S : Space) (F : Effective) where
  open Over S
  open Effective F

  -- A ∩ X_c(k) = D_ω(U_k) ∩ X_c(k) for every k, the family U given by a code.
  Kᶜ : Classification → Set
  Kᶜ A = ∃ λ u → KBy (opens u) A

  -- In the two-case form, without excluded middle.
  backwards : ∀ u A → Cases.KBy Bounded (opens u) A → Cases.MarkovBy (backward u) A
  backwards u A ok =
    Cases.represented (backward u) _ A (backs u) (Cases.backwards (opens u) A ok)

  -- The classes in the two-case form of Correct.
  Markov₂ K₂ Kᶜ₂ : Classification → Set
  Markov₂ A = ∃ λ p → Cases.MarkovBy p A
  K₂ A = ∃ λ U → Cases.KBy Bounded U A
  Kᶜ₂ A = ∃ λ u → Cases.KBy Bounded (opens u) A

  -- The theorem with no classical step: the Markov class is contained in the
  -- K class, and every K class whose family has a code is a Markov class.
  coincide₂ : ∀ A → (Markov₂ A → K₂ A) × (Kᶜ₂ A → Markov₂ A) × (Kᶜ₂ A → K₂ A)
  coincide₂ A =
    (λ { (p , ok) → basic (enumerate p) , Cases.forwards p A ok }) ,
    (λ { (u , ok) → backward u , backwards u A ok }) ,
    (λ { (u , ok) → opens u , ok })

  -- With excluded middle, as in the paper: the Markov class is contained in the
  -- K class, and every K class whose family has a code is a Markov class, its
  -- test computed from that code.
  coincide′ : Classical → ∀ A → (Markov A → K A) × (Kᶜ A → Markov A) × (Kᶜ A → K A)
  coincide′ lem A =
    proj₁ (coincide lem A) ,
    (λ { (u , ok) → backward u , proj₂ (proj₂ (coincide lem A)) (opens u) (backward u) ok (backs u) }) ,
    (λ { (u , ok) → opens u , ok })
