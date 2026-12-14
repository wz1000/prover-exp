{-# OPTIONS --safe #-}

module Base.Accessibility.Independence where

open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Countermodels
open import Shared.Kernel.Rules using (_⊢_)
open import Shared.Kernel.Step using (check; check-derives; _⊦_)
open import Shared.Kernel.Syntax
import Base.Consistency.Consistency as Base

private
  module In (P : Set) where
    open Constant P
    open Base.WithSeed choice

    forces : ∀ l a b → [] ⊢ Imp (Forms l) (Same l a b) → P
    forces l a b d = proj₁ (members l _ _) (sound d .wherever (λ _ → Nil) [] (formed l))

    forbids : ∀ l a b → [] ⊢ Imp (Forms l) (Imp (Same l a b) Bot) → ¬ P
    forbids l a b d h = sound d .wherever (λ _ → Nil) [] (formed l) (proj₂ (members l _ _) h)

  module Full = Base.WithSeed (Constant.choice ⊤)

formation : ∀ l → Independent ([] ⊢_) (Forms l)
formation l =
  (λ d → unformed l (Base.sound d .Base.wherever (λ _ → Nil) [])) ,
  (λ d → Full.sound d .Full.wherever (λ _ → Nil) [] (Constant.formed ⊤ l))

cannot-force : ∀ l a b → ¬ ([] ⊢ Imp (Forms l) (Same l a b))
cannot-force = In.forces ⊥

cannot-forbid : ∀ l a b → ¬ ([] ⊢ Imp (Forms l) (Imp (Same l a b) Bot))
cannot-forbid l a b d = In.forbids ⊤ l a b d tt

no-certificate : ∀ l π → Independent (λ p → check π ≡ just ([] ⊦ p)) (Forms l)
no-certificate l π =
  (λ ok → proj₁ (formation l) (check-derives π ok)) ,
  (λ ok → proj₂ (formation l) (check-derives π ok))
