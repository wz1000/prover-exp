{-# OPTIONS --safe #-}

module Base.Accessibility.Induction where

open import Data.Empty using (⊥)
open import Data.Integer using (+_)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Product using (_×_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Base.Consistency.Consistency using (Valid; wherever) renaming (checked to original)
open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Agreement.Accessibility using (graphInduction)
open import Shared.Kernel.Step using (check; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (_·_⇓_)
open import Shared.Semantics.Model using (⟦_⟧; Memberᴹ)

valid : ∀ η → ⟦ graphInduction ⟧ η
valid η s x formed f _ progress = go (AtLevel.invert 0 formed)
  where
    open Graph s

    Holds : Tree → Set
    Holds y = ∃ λ t → (f · y ⇓ t) × Memberᴹ (+ 1) t TRefl TRefl

    go : ∀ {y} → Ready y → Holds y
    go {y} (ready total down) = progress y total λ z e → go (down e)

checked : ∀ π {g p} → check π ≡ just (g ⊦ Imp graphInduction p) → Valid g p
checked π ok .wherever η hs = original π ok .wherever η hs (valid η)

consistent : ∀ π → check π ≡ just ([] ⊦ Imp graphInduction Bot) → ⊥
consistent π ok = checked π ok .wherever (λ _ → Nil) []
