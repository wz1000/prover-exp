{-# OPTIONS --safe #-}

-- The logic of trees with evaluation and the order of the program.
--
-- With evaluation the order on notations need not come in as atoms: the
-- program of `Programs` orders them. The logic proves transfinite
-- induction along the notations below each ω_k as the program orders
-- them, from the equations of the order with the program's relations in
-- them (`ProgramOrder`); the ordinals below ω_k are laid in order along
-- that order, and all below ε₀ along the whole of it (`ProgramTrue`); and
-- the logic proves transfinite induction along no order along which the
-- ordinals below ε₀ can be laid in order (`WithEvaluation`), in
-- particular not along the whole of the program's order.
module ExactEvaluation where

open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Cantor using (O; _<_)
open import Evaluation using (Evalᵣ)
open import Exact using (ν; ω-tower)
open import Notations using (Notation-order)
open import ProgramOrder using (Equations; Program-below; from-equations; put)
open import ProgramTrue using (laid-program; laid-whole)
open import Semantics Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) using (⟦_⟧)
open import Step using (Proof; check; _⊦_)
open import Syntax using (Tree; Fm; Imp)
open import Truth using (ruled)
open import UpperBound using (TI; _⟨_,_⟩)
open import WithEvaluation using (with-evaluation; proper; not-along-ε₀-true-with-evaluation; module Std)

-- It does not prove it along the whole of the program's order.
not-the-whole-program :
  ∀ p₀ π → with-evaluation π ≡ true → ¬ (check π ≡ just ([] ⊦ TI (put Notation-order) p₀))
not-the-whole-program p₀ π used accepted =
  not-along-ε₀-true-with-evaluation (put Notation-order) p₀ refl π used accepted (λ _ → Syntax.Nil) ν
    (laid-whole _)

-- All together.
exact-with-evaluation :
  (∀ k p₀ → Σ[ π ∈ Proof ] with-evaluation π ≡ true
     × check π ≡ just ([] ⊦ Imp Equations (TI (Program-below k) p₀)))
  × (∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Program-below k ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ Prec p₀ → ruled proper Prec ≡ true
     → ∀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
     → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (Std.env η)))
exact-with-evaluation = from-equations , laid-program , not-along-ε₀-true-with-evaluation
