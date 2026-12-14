{-# OPTIONS --safe #-}

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Level using (0ℓ)

module Base.Consistency.Signed (em : ExcludedMiddle 0ℓ) where

open import Data.List using (length)
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Shared.Evaluation.Evaluation using (Evalᵣ; eval-sound)
open import Shared.Kernel.Definition using (arity; unfold)
open import Shared.Kernel.Rules using (_⊢_)
open import Shared.Kernel.Step using (check; check-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Signed.Formation using (Typeˢ; Memberˢ)
open import Shared.Semantics.Signed.Model em
open import Base.Consistency.Soundness Evalᵣ Typeˢ Memberˢ public using (Valid; wherever; soundness)
import Base.Consistency.Consistency as Old

unfolds : ∀ p args → length args ≡ arity p → ∀ η →
  ⟦ unfold p args ⟧ η ↔ ⟦ Atomic p args ⟧ η
unfolds p args len η =
  let f , f′ = agree (unfold p args) η
      g , g′ = agree (Atomic p args) η
      h , h′ = Old.unfolds p args len η
   in (g′ ∘ h ∘ f) , (f′ ∘ h′ ∘ g)

sound : ∀ {g p} → g ⊢ p → Valid g p
sound = soundness unfolds (λ budget env code eq → eval-sound budget env code eq)

checked : ∀ π {g p} → check π ≡ just (g ⊦ p) → Valid g p
checked π accepted = sound (check-derives π accepted)
