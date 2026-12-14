{-# OPTIONS --safe #-}

-- The names of free variables.
module Shared.Kernel.Names where

open import Data.Nat using (ℕ)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (no)
open import Relation.Nullary.Decidable using (map′)

-- A name is one written in a formula, or stands for an argument of a
-- predicate while its clauses are made into its meaning: the kernel
-- writes the latter as "$" and the argument's number.
data Name : Set where
  named : String → Name
  slot : ℕ → Name

private
  named-injective : ∀ {s t} → named s ≡ named t → s ≡ t
  named-injective refl = refl

  slot-injective : ∀ {i j} → slot i ≡ slot j → i ≡ j
  slot-injective refl = refl

_≟ⁿ_ : DecidableEquality Name
named s ≟ⁿ named t = map′ (cong named) named-injective (s ≟ˢ t)
named s ≟ⁿ slot j = no λ ()
slot i ≟ⁿ named t = no λ ()
slot i ≟ⁿ slot j = map′ (cong slot) slot-injective (i ≟ᴺ j)
