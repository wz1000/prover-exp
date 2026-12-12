{-# OPTIONS --safe #-}

-- The logic of trees with evaluation and the order of the program.
--
-- With evaluation the order on notations need not come in as atoms: the
-- program of `Programs` orders them. The logic proves the equations of the
-- order of the program's relations (`ProgramEquations`), and so
-- transfinite induction along the notations below each ω_k as the
-- program orders them, from nothing; the ordinals below ω_k are laid in
-- order along that order, and all below ε₀ along the whole of it
-- (`ProgramTrue`); and the logic proves transfinite induction along no
-- order along which the ordinals below ε₀ can be laid in order
-- (`WithEvaluation`), in particular not along the whole of the program's.
module ExactEvaluation where

open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Cantor using (_<_)
open import Evaluation using (Evalᵣ)
open import Exact using (ν; ω-tower)
open import Notations using (ωᵗ)
open import ProgramEquations using (lower-bound-with-evaluation)
open import ProgramOrder using (Program-below; Program-order)
open import Programs using (Nᵖ; Lᵖ)
open import ProgramTrue using (laid-program; laid-whole)
open import Semantics Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) using (⟦_⟧)
open import Step using (Proof; check; _⊦_)
open import Syntax using (Tm; Fm; And; var; bound)
open import UpperBound using (TI; _⟨_,_⟩)
open import WithEvaluation using (with-evaluation; not-along-ε₀-true-with-evaluation)

-- The order is the program's: x is a notation, y is one, and x is below y;
-- below ω_k, and y is below ω_k.

private
  x y : Tm 2
  x = var (bound 0F)
  y = var (bound 1F)

the-order : Program-order ≡ And (Nᵖ x) (And (Nᵖ y) (Lᵖ x y))
the-order = refl

the-order-below : ∀ k → Program-below k ≡ And (Nᵖ x) (And (Nᵖ y) (And (Lᵖ x y) (Lᵖ y (ωᵗ k))))
the-order-below k = refl

-- The logic does not prove transfinite induction along the whole of it.
not-the-whole-program :
  ∀ p₀ π → with-evaluation π ≡ true → ¬ (check π ≡ just ([] ⊦ TI Program-order p₀))
not-the-whole-program p₀ π used accepted =
  not-along-ε₀-true-with-evaluation Program-order p₀ refl π used accepted (λ _ → Syntax.Nil) ν (laid-whole _)

-- All together.
exact-with-evaluation :
  (∀ k p₀ → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ TI (Program-below k) p₀))
  × (∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Program-below k ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ η {β γ} → β < γ → ⟦ Program-order ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ p₀ π → with-evaluation π ≡ true → ¬ (check π ≡ just ([] ⊦ TI Program-order p₀)))
exact-with-evaluation = lower-bound-with-evaluation , laid-program , laid-whole , not-the-whole-program
