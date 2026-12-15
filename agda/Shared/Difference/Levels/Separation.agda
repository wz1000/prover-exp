{-# OPTIONS --safe #-}

-- The separation claimed for one presentation of ω, stated: a presentation of
-- type ω, a space and a property in the Markov class at that presentation
-- and in no K class whose family is given by a code. Type ω is asked under
-- double negation, since the number of predecessors of a rank need not be
-- computable, and is for the separating order. Not proved here; what is
-- proved is that no presentation with a normal form can witness it except by
-- the difference between families given by codes and families given by
-- arbitrary functions, since there the Markov class lies in the K class.
open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Levels.Separation (N : Numbering) where

open Numbering N hiding (fix; fixed)
open import Shared.Difference.Levels.Presentation
open import Shared.Difference.Levels.Classes N using (module At)
open import Shared.Difference.Omega.Classes N using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.Decoded N as Decoded
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat as ℕ using (ℕ)
open import Data.Nat.Properties as ℕₚ using (≤-refl; m≤n⇒m<n∨m≡n; ≤-pred)
open import Data.Product using (∃; _×_; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

-- Every rank has a rank above it and finitely many below it.
OfTypeω : Presentation → Set
OfTypeω P = (∀ r → ¬ ¬ (∃ λ q → r < q)) × (∀ r → ¬ ¬ (∃ λ (l : List Rank) → ∀ q → q < r → q ∈ l))
  where open Presentation P

-- The natural presentation has both, without double negation.
natural : OfTypeω omega
natural = (λ r no → no (ℕ.suc r , ≤-refl)) , (λ r no → no (below r , counted r))
  where
    below : ℕ → List ℕ
    below ℕ.zero = []
    below (ℕ.suc r) = r ∷ below r

    counted : ∀ r q → q ℕ.< r → q ∈ below r
    counted (ℕ.suc r) q lt with m≤n⇒m<n∨m≡n (≤-pred lt)
    ... | inj₁ smaller = there (counted r q smaller)
    ... | inj₂ refl = here refl

module At′ (P : Presentation) (S : Space) where
  open At.Over P S public

  -- The property is a Markov property at P and no family given by a code
  -- puts it at level P.
  Separated : (Code → At.Opens P) → Classification → Set
  Separated opens A = Markov A × (∀ u → ¬ KBy (opens u) A)

-- Claim C: for families read from codes at every presentation, some
-- presentation of type ω, space and property are separated.
Separation : ((P : Presentation) → Code → At.Opens P) → Set₁
Separation opens = ∃ λ P → OfTypeω P × ∃ λ S → ∃ λ A → At′.Separated P S (opens P) A

-- At a presentation with a normal form, with the fixed point of the decoded
-- switching procedure, the Markov class lies in the K class: a separation
-- there would only separate code families from arbitrary ones.
normal-forms : Classical → ∀ P (F : Form.Normal P) → Decoded.Switching P (Form.Normal.slot F) →
  ∀ S A → At.Over.Markov P S A → At.Over.K P S A
normal-forms lem P F Sw S A = proj₁ (Decoded.Classes.classes P F Sw S lem A)
