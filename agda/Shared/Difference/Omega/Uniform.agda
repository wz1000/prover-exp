{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Uniform where

open import Shared.Difference.Omega.Programs using (Tree; size)
open import Shared.Difference.Omega.Machine using (Test; Names)
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Omega.General numbering public using (Event; batch; Hit)
open import Shared.Difference.Omega.CompileBack public using (opens; specialize; compiled)
import Shared.Difference.Omega.General numbering as General
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (∃; _×_)

Bounded : ℕ → (Tree → Set) → Set
Bounded k E = ∃ λ e → size e ≤ k × Names e E

uniform : ∀ p k E t → Bounded k E →
  (∀ e → Names e E → Correct (Test p e) t) → Correct (Hit (batch p) k E) t
uniform = General.uniform
