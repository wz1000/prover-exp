{-# OPTIONS --safe #-}

module Shared.Accessibility.Countermodels where

open import Data.Integer using (ℤ)
open import Data.Product using (_,_; _×_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Kernel.Definition using (below)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (Seed; Rel; module WithSeed)
import Shared.Semantics.Model as Model

open Graph Self.step using (node; family)

A : Tree
A = node Nil

Forms : ℤ → Fm 0
Forms l = EqType l (embed A) (embed A)

Same : ℤ → Tree → Tree → Fm 0
Same l a b = EqMember l (embed A) (embed a) (embed b)

unformed : ∀ l → ¬ Model.Typeᴹ l A A
unformed l = Self.unformed (below l) Nil

module Assign (R : Rel)
  (sym : ∀ {a b} → R a b → R b a)
  (trans : ∀ {a b c} → R a b → R b c → R a c)
  where

  choice : Seed
  choice = record
    { start = 0
    ; enabled = ⊤
    ; family = family Nil
    ; repeats = λ _ → Self.repeats Nil
    ; relation = R
    ; symmetric = sym
    ; transitive = trans
    }

  open WithSeed choice
  open Model.WithSeed choice

  formed : ∀ l → Typeᴹ l A A
  formed l = OfLevel.seed tt

  members : ∀ l a b → Memberᴹ l A a b ↔ R a b
  members l a b =
    (λ (p , e) → OfLevel.uv (below l) p (formed l) e) , (λ e → formed l , e)

module Constant (P : Set) where
  open Assign (λ _ _ → P) (λ x → x) (λ x _ → x) public

Independent : (Fm 0 → Set) → Fm 0 → Set
Independent proves p = (¬ proves p) × (¬ proves (Imp p Bot))
