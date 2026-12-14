{-# OPTIONS --safe #-}

-- Gentzen's proof with the order of the program.
--
-- Put the program's relations for the three atoms of the order: Gentzen's
-- proof stays a first-order proof (`Transport`), so the logic of trees
-- with evaluation proves, for every k, transfinite induction along the
-- notations below ω_k as the program orders them, from the equations
-- Gentzen's proof uses, with the program's relations in them.
module Base.Programs.ProgramOrder where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

import Shared.Reflection.FirstOrder as FirstOrder
open import Shared.ProofTheory.Gentzen as Gentzen using (from-used)
open import Shared.ProofTheory.Notations as Notations using (Used; Below; Notation-order)
open import Base.Programs.Passed as Passed using (both-true)
open import Base.Programs.Programs as Programs
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Syntax as Syntax using (Fm; Imp)
open import Base.Ordinals.UpperBound as UpperBound using (TI)
open import Shared.Reflection.WithEvaluation as WithEvaluation using (allowedₑ; with-evaluation)

open import Base.Programs.Transport Nᵖ Lᵖ Eᵖ N-sub L-sub E-sub N-names L-names E-names public using (put; put-sub)
open import Base.Programs.Transport Nᵖ Lᵖ Eᵖ N-sub L-sub E-sub N-names L-names E-names using (moved)
open import Shared.Reflection.Derivations FirstOrder.allowed (λ _ e → e) using (_⊩_; proved; uses)

-- A first-order proof is one of the fragment with evaluation.

private
  holds : ∀ {b c} → b ≡ true → c ≡ true → b ∧ c ≡ true
  holds refl refl = refl

  open Using allowedₑ (λ _ → ⊤) (λ _ _ _ _ → tt) using () renaming (within to withinₑ)
  open Using FirstOrder.allowed (λ _ → ⊤) (λ _ _ _ _ → tt) using () renaming (within to within₁)

mutual
  widened : ∀ π → uses π ≡ true → with-evaluation π ≡ true
  widened (proof r) u with both-true (FirstOrder.allowed (forget r)) u
  ... | a , w = holds (rules r a) (inside r w)

  private
    rules : ∀ r → FirstOrder.allowed (forget r) ≡ true → allowedₑ (forget r) ≡ true
    rules (Assume _) _ = refl
    rules (ImpI _ _) _ = refl
    rules (ImpE _ _) _ = refl
    rules (AndI _ _) _ = refl
    rules (AndE1 _) _ = refl
    rules (AndE2 _) _ = refl
    rules (OrI1 _ _) _ = refl
    rules (OrI2 _ _) _ = refl
    rules (OrE _ _ _) _ = refl
    rules (BotE _ _) _ = refl
    rules (AllI _ _) _ = refl
    rules (AllE _ _) _ = refl
    rules (ExI _ _ _) _ = refl
    rules (ExE _ _ _) _ = refl
    rules (Refl _) _ = refl
    rules (Subst _ _ _) _ = refl
    rules (PairInj1 _) _ = refl
    rules (PairInj2 _) _ = refl
    rules (Clash _) _ = refl
    rules (EqDec _ _) _ = refl
    rules (Induct _ _ _) _ = refl
    rules (Cited _ _) _ = refl

    two : ∀ a b → uses a ∧ uses b ≡ true → with-evaluation a ∧ with-evaluation b ≡ true
    two a b u with both-true (uses a) u
    ... | ua , ub = holds (widened a ua) (widened b ub)

    inside : ∀ r → within₁ r ≡ true → withinₑ r ≡ true
    inside (Assume _) _ = refl
    inside (ImpI _ a) u = widened a u
    inside (ImpE a b) u = two a b u
    inside (AndI a b) u = two a b u
    inside (AndE1 a) u = widened a u
    inside (AndE2 a) u = widened a u
    inside (OrI1 a _) u = widened a u
    inside (OrI2 _ a) u = widened a u
    inside (OrE a b c) u with both-true (uses a) u
    ... | ua , rest = holds (widened a ua) (two b c rest)
    inside (BotE _ a) u = widened a u
    inside (AllI _ a) u = widened a u
    inside (AllE _ a) u = widened a u
    inside (ExI _ _ a) u = widened a u
    inside (ExE _ a b) u = two a b u
    inside (Refl _) _ = refl
    inside (Subst _ a b) u = two a b u
    inside (PairInj1 a) u = widened a u
    inside (PairInj2 a) u = widened a u
    inside (Clash a) u = widened a u
    inside (EqDec _ _) _ = refl
    inside (Induct _ a b) u = two a b u
    inside (Fold _ _ a) u = widened a u
    inside (Unfold a) u = widened a u
    inside (EvalRun _ _ _) _ = refl
    inside (Cited _ a) u = widened a u

-- The equations, and the order of the notations below ω_k, with the
-- program's relations.

Equations : Fm 0
Equations = put Used

Program-below : ℕ → Fm 2
Program-below k = put (Below k)

Program-order : Fm 2
Program-order = put Notation-order

-- The logic with evaluation proves transfinite induction along it, for
-- every k and any atom of one argument, from the equations.
from-equations :
  ∀ k p₀ → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ Imp Equations (TI (Program-below k) p₀))
from-equations k p₀ = closed (moved (from-used k p₀))
  where
    closed : ∀ {p} → [] ⊩ p → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ p)
    closed (proved π [] f a w) = π , widened π f , a
    closed (proved π (h ∷ g) f a w) with w (here refl)
    ... | ()
