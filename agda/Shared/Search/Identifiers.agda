{-# OPTIONS --safe #-}

module Shared.Search.Identifiers where

import Data.Empty
open import Data.List using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (suc-injective)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (yes; no)

open import Shared.Difference.Omega.Programs using (reached; diagonal)
open import Shared.Kernel.Names
open import Shared.Kernel.Renaming using (module Rename)
open import Shared.Kernel.ReplayNames using (module Replay)
open import Shared.Search.Alphabet using (forced; natural-alphabet)

private
  strings : String → ℕ
  strings = proj₁ (forced natural-alphabet)

  unique : ∀ {s t} → strings s ≡ strings t → s ≡ t
  unique = proj₂ (forced natural-alphabet)

  pair : ℕ → ℕ → ℕ
  pair i j = proj₁ (reached i j)

  parts : ∀ {i j k l} → pair i j ≡ pair k l → (i , j) ≡ (k , l)
  parts {i} {j} {k} {l} e =
    trans (sym (proj₂ (reached i j))) (trans (cong diagonal e) (proj₂ (reached k l)))

  spare : Name → ℕ
  spare (named s) = pair 0 (strings s)
  spare (slot i) = pair 1 i

  distinct : ∀ x y → spare x ≡ spare y → x ≡ y
  distinct (named s) (named t) e = cong named (unique (cong proj₂ (parts e)))
  distinct (slot i) (slot j) e = cong slot (cong proj₂ (parts e))
  distinct (named s) (slot i) e with parts {0} {strings s} {1} {i} e
  ... | ()
  distinct (slot i) (named t) e with parts {1} {i} {0} {strings t} e
  ... | ()

-- First occurrence, extended to an injection on names outside the table.
index : List Name → Name → ℕ
index [] x = spare x
index (z ∷ zs) x with x ≟ⁿ z
... | yes _ = 0
... | no _ = suc (index zs x)

small : ∀ xs {x} → x ∈ xs → index xs x < length xs
small (z ∷ zs) {x} found with x ≟ⁿ z
... | yes _ = s≤s z≤n
... | no ne with found
...   | here e = Data.Empty.⊥-elim (ne e)
...   | there later = s≤s (small zs later)

injective : ∀ xs {x y} → index xs x ≡ index xs y → x ≡ y
injective [] {x} {y} = distinct x y
injective (z ∷ zs) {x} {y} with x ≟ⁿ z | y ≟ⁿ z
... | yes l | yes r = λ _ → trans l (sym r)
... | yes _ | no _ = λ ()
... | no _ | yes _ = λ ()
... | no _ | no _ = λ e → injective zs (suc-injective e)

variable-id : List Name → Name → Name
variable-id xs x = slot (index xs x)

separate : ∀ xs {x y} → variable-id xs x ≡ variable-id xs y → x ≡ y
separate xs e = injective xs (slots e)
  where
    slots : ∀ {i j} → slot i ≡ slot j → i ≡ j
    slots refl = refl

module Numbered (xs : List Name) = Rename (variable-id xs) (separate xs)
module NumberedReplay (xs : List Name) = Replay (variable-id xs) (separate xs)
