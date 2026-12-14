{-# OPTIONS --safe #-}

module Shared.Accessibility.Converse where

open import Data.Integer using (+_)
open import Data.Product using (_×_; _,_; ∃)
open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Agreement.Accessibility using (converse)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (_·_⇓_)
open import Shared.Semantics.Model using (⟦_⟧; Memberᴹ)

valid : ∀ η → ⟦ converse ⟧ η
valid η s r x (_ , covers) formed f _ progress = go (AtLevel.invert 0 formed)
  where
    open Graph s

    Holds : Tree → Set
    Holds y = ∃ λ t → (f · y ⇓ t) × Memberᴹ (+ 0) t TRefl TRefl

    go : ∀ {y} → Ready y → Holds y
    go {y} (ready _ down) = progress y λ z e → go (down (covers z y e))
