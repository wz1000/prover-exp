{-# OPTIONS --safe #-}

module Shared.Kernel.Assumptions where

open import Data.List using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Rules using (Hyps; delete)
open import Shared.Kernel.Syntax using (Fm)

private
  variable
    g d h k : Hyps
    p : Fm 0

module Hypotheses (a : Fm 0) where
  data Inserts : Hyps → Hyps → Set where
    empty : Inserts [] []
    keep : Inserts h g → Inserts (p ∷ h) (p ∷ g)
    extra : Inserts h g → Inserts (a ∷ h) g

  join : Inserts h g → Inserts k d → Inserts (h ++ k) (g ++ d)
  join empty b = b
  join (keep i) b = keep (join i b)
  join (extra i) b = extra (join i b)

  remove : ∀ p → Inserts h g → Inserts (delete p h) (delete p g)
  remove p empty = empty
  remove p (keep {p = q} i) with q ≟ᶠ p
  ... | yes _ = remove p i
  ... | no _ = keep (remove p i)
  remove p (extra i) with a ≟ᶠ p
  ... | yes _ = remove p i
  ... | no _ = extra (remove p i)

  cancel : Inserts h g → delete a h ≡ delete a g
  cancel empty = refl
  cancel (keep {p = q} i) with q ≟ᶠ a
  ... | yes _ = cancel i
  ... | no _ = cong (q ∷_) (cancel i)
  cancel (extra i) with a ≟ᶠ a
  ... | yes _ = cancel i
  ... | no f with () ← f refl

  insert : ∀ {P : Fm 0 → Set} → P a → Inserts h g → Every P g → Every P h
  insert m empty [] = []
  insert m (keep i) (p ∷ ps) = p ∷ insert m i ps
  insert m (extra i) ps = m ∷ insert m i ps
