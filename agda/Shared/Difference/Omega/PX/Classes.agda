{-# OPTIONS --safe #-}

-- The classes at level ω for PX programs, on any effective space: the Markov
-- class is contained in the K class, and every K class whose family is a PX
-- program is a Markov class, its test a PX program that a PX program
-- computes from the family's code.
module Shared.Difference.Omega.PX.Classes where

open import Data.Product using (_×_)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.PX.Backward using (effective)
open import Shared.Difference.Omega.Classes numbering using (Space; module Over)
open import Shared.Difference.Omega.Effective numbering using (module Coded)

module _ (S : Space) where
  open Over S using (Classification; Markov; K)
  open Coded S effective using (Kᶜ; coincide′; Markov₂; K₂; Kᶜ₂; coincide₂)

  -- In the two-case form, with no classical step.
  classes₂ : ∀ A → (Markov₂ A → K₂ A) × (Kᶜ₂ A → Markov₂ A) × (Kᶜ₂ A → K₂ A)
  classes₂ = coincide₂

  -- Read as membership in D_ω, through Levels.toDω.
  classes : Classical → ∀ A → (Markov A → K A) × (Kᶜ A → Markov A) × (Kᶜ A → K A)
  classes = coincide′
