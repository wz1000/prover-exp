{-# OPTIONS --safe #-}

-- The names of free variables.
module Names where

open import Data.Nat using (ℕ)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

-- A name is one written in a formula, or stands for an argument of a
-- predicate while its clauses are made into its meaning: the kernel
-- writes the latter as "$" and the argument's number.
data Name : Set where
  named : String → Name
  slot : ℕ → Name

_≟ⁿ_ : DecidableEquality Name
named s ≟ⁿ named t with s ≟ˢ t
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
named s ≟ⁿ slot j = no λ ()
slot i ≟ⁿ named t = no λ ()
slot i ≟ⁿ slot j with i ≟ᴺ j
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
