{-# OPTIONS --safe #-}

-- What follows from a test's having passed.
module Base.Programs.Passed where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no; does)

private
  variable
    A : Set

then-just :
  ∀ b {x : Maybe A} {y} → (if b then x else nothing) ≡ just y → (b ≡ true) × (x ≡ just y)
then-just true eq = refl , eq

else-just :
  ∀ b {x : Maybe A} {y} → (if b then nothing else x) ≡ just y → (b ≡ false) × (x ≡ just y)
else-just false eq = refl , eq

both-true : ∀ b {c} → b ∧ c ≡ true → (b ≡ true) × (c ≡ true)
both-true true eq = refl , eq

both-false : ∀ b {c} → b ∨ c ≡ false → (b ≡ false) × (c ≡ false)
both-false false eq = refl , eq

not-true : ∀ b → not b ≡ true → b ≡ false
not-true false eq = refl

is : ∀ {P : Set} (decided : Dec P) → does decided ≡ true → P
is (yes p) eq = p

is-not : ∀ {P : Set} (decided : Dec P) → does decided ≡ false → P → ⊥
is-not (no ne) eq = ne

-- And the other way.
does-so : ∀ {P : Set} (decided : Dec P) → P → does decided ≡ true
does-so (yes _) p = refl
does-so (no ne) p with () ← ne p
