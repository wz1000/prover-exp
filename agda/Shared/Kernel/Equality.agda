{-# OPTIONS --safe #-}

-- Whether two formulas are the same can be told: a hypothesis is
-- discharged by being the formula it is.
module Shared.Kernel.Equality where

open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠⁱⁿ_)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ)
open import Data.Integer.Properties using () renaming (_≟_ to _≟ᶻ_)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Names as Names
open import Shared.Kernel.Syntax as Syntax

private
  variable
    n : ℕ

_≟ᵗʳᵉᵉ_ : DecidableEquality Tree
atom s ≟ᵗʳᵉᵉ atom t with s ≟ˢ t
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
atom s ≟ᵗʳᵉᵉ (_ ∙ _) = no λ ()
(_ ∙ _) ≟ᵗʳᵉᵉ atom t = no λ ()
(l ∙ r) ≟ᵗʳᵉᵉ (l′ ∙ r′) with l ≟ᵗʳᵉᵉ l′ | r ≟ᵗʳᵉᵉ r′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }

_≟ᵛ_ : DecidableEquality (Var n)
bound i ≟ᵛ bound j with i ≟ᶠⁱⁿ j
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
bound i ≟ᵛ free y = no λ ()
free x ≟ᵛ bound j = no λ ()
free x ≟ᵛ free y with x ≟ⁿ y
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }

_≟ᵗ_ : DecidableEquality (Tm n)
atom s ≟ᵗ atom t with s ≟ˢ t
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
atom s ≟ᵗ (_ ∙ _) = no λ ()
atom s ≟ᵗ var _ = no λ ()
(_ ∙ _) ≟ᵗ atom t = no λ ()
(l ∙ r) ≟ᵗ (l′ ∙ r′) with l ≟ᵗ l′ | r ≟ᵗ r′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }
(_ ∙ _) ≟ᵗ var _ = no λ ()
var x ≟ᵗ atom t = no λ ()
var x ≟ᵗ (_ ∙ _) = no λ ()
var x ≟ᵗ var y with x ≟ᵛ y
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }

_≟ˢˢ_ : DecidableEquality (List (Tm n))
[] ≟ˢˢ [] = yes refl
[] ≟ˢˢ (_ ∷ _) = no λ ()
(_ ∷ _) ≟ˢˢ [] = no λ ()
(s ∷ ss) ≟ˢˢ (t ∷ ts) with s ≟ᵗ t | ss ≟ˢˢ ts
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }

_≟ᵖ_ : DecidableEquality Pred
Evaluates ≟ᵖ Evaluates = yes refl
Evaluates ≟ᵖ SameType _ = no λ ()
Evaluates ≟ᵖ SameMember _ = no λ ()
SameType _ ≟ᵖ Evaluates = no λ ()
SameType i ≟ᵖ SameType j with i ≟ᶻ j
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
SameType _ ≟ᵖ SameMember _ = no λ ()
SameMember _ ≟ᵖ Evaluates = no λ ()
SameMember _ ≟ᵖ SameType _ = no λ ()
SameMember i ≟ᵖ SameMember j with i ≟ᶻ j
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }

_≟ᶠ_ : DecidableEquality (Fm n)
Equal s t ≟ᶠ Equal s′ t′ with s ≟ᵗ s′ | t ≟ᵗ t′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }
Atomic p ts ≟ᶠ Atomic p′ ts′ with p ≟ᵖ p′ | ts ≟ˢˢ ts′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }
Bot ≟ᶠ Bot = yes refl
And p q ≟ᶠ And p′ q′ with p ≟ᶠ p′ | q ≟ᶠ q′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }
Or p q ≟ᶠ Or p′ q′ with p ≟ᶠ p′ | q ≟ᶠ q′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }
Imp p q ≟ᶠ Imp p′ q′ with p ≟ᶠ p′ | q ≟ᶠ q′
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }
All p ≟ᶠ All p′ with p ≟ᶠ p′
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
Ex p ≟ᶠ Ex p′ with p ≟ᶠ p′
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
-- Formulas of different forms differ.
(Equal _ _) ≟ᶠ (Atomic _ _) = no λ ()
(Equal _ _) ≟ᶠ Bot = no λ ()
(Equal _ _) ≟ᶠ (And _ _) = no λ ()
(Equal _ _) ≟ᶠ (Or _ _) = no λ ()
(Equal _ _) ≟ᶠ (Imp _ _) = no λ ()
(Equal _ _) ≟ᶠ (All _) = no λ ()
(Equal _ _) ≟ᶠ (Ex _) = no λ ()
(Atomic _ _) ≟ᶠ (Equal _ _) = no λ ()
(Atomic _ _) ≟ᶠ Bot = no λ ()
(Atomic _ _) ≟ᶠ (And _ _) = no λ ()
(Atomic _ _) ≟ᶠ (Or _ _) = no λ ()
(Atomic _ _) ≟ᶠ (Imp _ _) = no λ ()
(Atomic _ _) ≟ᶠ (All _) = no λ ()
(Atomic _ _) ≟ᶠ (Ex _) = no λ ()
Bot ≟ᶠ (Equal _ _) = no λ ()
Bot ≟ᶠ (Atomic _ _) = no λ ()
Bot ≟ᶠ (And _ _) = no λ ()
Bot ≟ᶠ (Or _ _) = no λ ()
Bot ≟ᶠ (Imp _ _) = no λ ()
Bot ≟ᶠ (All _) = no λ ()
Bot ≟ᶠ (Ex _) = no λ ()
(And _ _) ≟ᶠ (Equal _ _) = no λ ()
(And _ _) ≟ᶠ (Atomic _ _) = no λ ()
(And _ _) ≟ᶠ Bot = no λ ()
(And _ _) ≟ᶠ (Or _ _) = no λ ()
(And _ _) ≟ᶠ (Imp _ _) = no λ ()
(And _ _) ≟ᶠ (All _) = no λ ()
(And _ _) ≟ᶠ (Ex _) = no λ ()
(Or _ _) ≟ᶠ (Equal _ _) = no λ ()
(Or _ _) ≟ᶠ (Atomic _ _) = no λ ()
(Or _ _) ≟ᶠ Bot = no λ ()
(Or _ _) ≟ᶠ (And _ _) = no λ ()
(Or _ _) ≟ᶠ (Imp _ _) = no λ ()
(Or _ _) ≟ᶠ (All _) = no λ ()
(Or _ _) ≟ᶠ (Ex _) = no λ ()
(Imp _ _) ≟ᶠ (Equal _ _) = no λ ()
(Imp _ _) ≟ᶠ (Atomic _ _) = no λ ()
(Imp _ _) ≟ᶠ Bot = no λ ()
(Imp _ _) ≟ᶠ (And _ _) = no λ ()
(Imp _ _) ≟ᶠ (Or _ _) = no λ ()
(Imp _ _) ≟ᶠ (All _) = no λ ()
(Imp _ _) ≟ᶠ (Ex _) = no λ ()
(All _) ≟ᶠ (Equal _ _) = no λ ()
(All _) ≟ᶠ (Atomic _ _) = no λ ()
(All _) ≟ᶠ Bot = no λ ()
(All _) ≟ᶠ (And _ _) = no λ ()
(All _) ≟ᶠ (Or _ _) = no λ ()
(All _) ≟ᶠ (Imp _ _) = no λ ()
(All _) ≟ᶠ (Ex _) = no λ ()
(Ex _) ≟ᶠ (Equal _ _) = no λ ()
(Ex _) ≟ᶠ (Atomic _ _) = no λ ()
(Ex _) ≟ᶠ Bot = no λ ()
(Ex _) ≟ᶠ (And _ _) = no λ ()
(Ex _) ≟ᶠ (Or _ _) = no λ ()
(Ex _) ≟ᶠ (Imp _ _) = no λ ()
(Ex _) ≟ᶠ (All _) = no λ ()
