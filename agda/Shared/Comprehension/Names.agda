{-# OPTIONS --safe #-}

module Shared.Comprehension.Names where

open import Data.Bool using (Bool; T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (_·_⇓_)

EM : Set₁
EM = (P : Set) → Dec P

Class : Set
Class = Tree → Bool

-- The object slot never receives a class or its name.
Holds : Tree → Tree → List Class → Set
Holds (atom "Head") x (a ∷ s) = T (a x)
Holds (atom "Skip" ∙ p) x (a ∷ s) = Holds p x s
Holds (atom "Pull" ∙ f ∙ p) x s = Σ[ y ∈ Tree ] (f · x ⇓ y) × Holds p y s
Holds (atom "If" ∙ p ∙ q) x s = Holds p x s → Holds q x s
Holds (atom "Objects" ∙ p) x s = ∀ y → Holds p (y ∙ x) s
Holds (atom "Classes" ∙ p) x s = ∀ a → Holds p x (a ∷ s)
Holds _ _ _ = ⊥

section : Tree → Tree → Tree → Tree
section d p s = atom "Class" ∙ d ∙ p ∙ s

counter : Tree → Tree → Tree → Tree
counter p x s = atom "Counter" ∙ p ∙ x ∙ s

module Classical (em : EM) (ground : Tree → Tree → Set) where
  bit : Set → Bool
  bit P with em P
  ... | yes _ = true
  ... | no _ = false

  reflect : ∀ P → T (bit P) → P
  reflect P with em P
  ... | yes p = λ _ → p
  ... | no _ = λ ()

  quote-bit : ∀ P → P → T (bit P)
  quote-bit P p with em P
  ... | yes _ = tt
  ... | no refute = ⊥-elim (refute p)

  pick : (Class → Set) → Class
  pick P with em (Σ[ a ∈ Class ] ¬ P a)
  ... | yes (a , refute) = a
  ... | no _ = λ _ → false

  enough : ∀ (P : Class → Set) → P (pick P) → ∀ a → P a
  enough P witness a with em (Σ[ b ∈ Class ] ¬ P b)
  ... | yes (b , refute) = ⊥-elim (refute witness)
  ... | no none with em (P a)
  ...   | yes pa = pa
  ...   | no refute = ⊥-elim (none (a , refute))

  mutual
    name : Tree → Class
    name (atom "Class" ∙ d ∙ p ∙ s) x = bit (Holds p x (names s))
    name (atom "Counter" ∙ p ∙ x ∙ s) = pick (λ a → Holds p x (a ∷ names s))
    name (atom "Lower" ∙ f) x = bit (ground f x)
    name _ = λ _ → false

    names : Tree → List Class
    names (a ∙ s) = name a ∷ names s
    names (atom _) = []

  named-universal : ∀ p x s →
    (∀ a → Holds p x (names (a ∙ s))) → Holds (atom "Classes" ∙ p) x (names s)
  named-universal p x s each =
    enough (λ a → Holds p x (a ∷ names s)) (each (counter p x s))
