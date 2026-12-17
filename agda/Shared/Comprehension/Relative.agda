{-# OPTIONS --safe #-}

open import Shared.Comprehension.Names

module Shared.Comprehension.Relative (em : EM) where

open import Data.Bool using (T)
open import Data.Integer using (+_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Accessibility.Countermodels using (A)
open import Shared.Agreement.Relative using (premise)
open import Shared.Comprehension.Model em using (module Construction)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (Seed; _·_⇓_; module WithSeed)
import Shared.Semantics.Model as M

lower : Tree → Tree → Set
lower f x = Σ[ u ∈ Tree ] (f · x ⇓ u) × M.Memberᴹ (+ 1) u TRefl TRefl

open Classical em lower
open Construction lower

choice : Seed
choice = record Assignment.choice { start = 2 }

open WithSeed choice
open M.WithSeed choice

unchanged : ∀ t a b → Memberᴹ (+ 1) t a b ≡ M.Memberᴹ (+ 1) t a b
unchanged t a b = refl

formed : Typeᴹ (+ 2) A A
formed = OfLevel.seed tt

entry : Tree → Tree → Set
entry a x = Memberᴹ (+ 2) A (a ∙ x) (a ∙ x)

get : ∀ a x → entry a x → T (name a x)
get a x (p , e) = proj₂ (OfLevel.uv 2 p formed e)

put : ∀ a x → T (name a x) → entry a x
put a x h = formed , refl , h

valid : ∀ η → ⟦ premise ⟧ η
valid η = A , formed , Laws.laws entry get put , λ f →
  let a = atom "Lower" ∙ f in a , λ x →
  (λ h → reflect (lower f x) (get a x h)) ,
  (λ h → put a x (quote-bit (lower f x) h))
