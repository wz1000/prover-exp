{-# OPTIONS --safe #-}

-- The equations of the order, proved of the program in the logic with
-- evaluation.
--
-- Each of the thirteen equations Gentzen's proof uses, with the program's
-- relations put for the atoms of the order, is proved from nothing by the
-- steps of `ProgramSteps`. Two need an induction: that what is below
-- b ∙ a and not below b nor b itself continues b with an exponent below a
-- goes by induction on the count of the walk the hint gives; that what
-- continues b ∙ d, for d below a, is below b ∙ a goes by induction on what
-- continues it. So the hypothesis of `ProgramOrder` is discharged: the
-- logic with evaluation proves, for every k, transfinite induction along
-- the program's order below ω_k.
module Base.Programs.ProgramEquations where

open import Data.Bool using (true)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Base.Consistency.Consistency as Consistency
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Shared.Semantics.Model as Model using (Typeᴹ; Memberᴹ)
open import Shared.Kernel.Names as Names
open import Shared.ProofTheory.Notations as Notations
  using ( n-atom; n-nil; n-left; n-right; n-bound; n-one; l-atom; l-pair; l-left; l-here; l-right
        ; e-atom; e-pair; e-refl; e-step)
open import Base.Programs.ProgramOrder as ProgramOrder using (Equations; Program-below; from-equations; put)
open import Base.Programs.Programs as Programs
import Shared.Semantics.Semantics as Semantics
open import Shared.Kernel.Step as Step using (Proof; check; _⊦_)
open import Shared.Kernel.Syntax as Syntax
open import Base.Ordinals.UpperBound as UpperBound using (TI)
open import Shared.Reflection.WithEvaluation as WithEvaluation using (with-evaluation)
open import Base.Programs.Unfolded as Unfolded
open import Shared.ProofTheory.Evaluating as Evaluating
open import Base.Programs.ProgramSteps as ProgramSteps

private
  cite : ∀ {Γ p} → [] ⊩ p → Γ ⊩ p
  cite = weak λ ()

-- Notations.

n-nil-proved : [] ⊩ put n-nil
n-nil-proved = exI _ Zero (exI _ Nil N-nil⁺)

n-left-proved : [] ⊩ put n-left
n-left-proved =
  allI _ λ b → allI _ λ a → impI (exE h0 λ _ → exE h0 λ _ →
    N-left⁻ h0 λ j w → exI _ (‵ j) (exI _ (‵ w) h0))

n-right-proved : [] ⊩ put n-right
n-right-proved =
  allI _ λ b → allI _ λ a → impI (exE h0 λ _ → exE h0 λ _ →
    N-right⁻ h0 λ j w → exI _ (‵ j) (exI _ (‵ w) h0))

n-bound-proved : [] ⊩ put n-bound
n-bound-proved =
  allI _ λ b → allI _ λ a → impI (exE h0 λ _ → exE h0 λ _ →
    N-bound⁻ h0
      (orI1 h0)
      (λ b′ a′ → orI2 (exI _ (‵ b′) (exI _ (‵ a′) (andI (≡sym (andE1 h0)) (orI1 (andE2 h0))))))
      λ b′ a′ j w → orI2 (exI _ (‵ b′) (exI _ (‵ a′)
        (andI (≡sym (andE1 h0)) (orI2 (exI _ (‵ j) (exI _ (‵ w) (andE2 h0))))))))

n-one-proved : [] ⊩ put n-one
n-one-proved =
  allI _ λ a → impI (exE h0 λ k → exE h0 λ w →
    exI _ (Succ (‵ k)) (exI _ (Nil ∙ (‵ w ∙ Nil)) (N-one⁺ h0)))

-- What continues p.

e-atom-proved : [] ⊩ put e-atom
e-atom-proved =
  allI _ λ p → allI _ λ x → impI (exE h0 λ _ →
    E-shape⁻ h0 (orI1 h0) λ y z → orI2 (exI _ (‵ y) (exI _ (‵ z) (≡sym h0))))

e-pair-proved : [] ⊩ put e-pair
e-pair-proved =
  allI _ λ p → allI _ λ x → allI _ λ d → impI (exE h0 λ _ →
    E-pair⁻ h0 (orI1 h0) λ j → orI2 (exI _ (‵ j) h0))

e-step-proved : [] ⊩ put e-step
e-step-proved =
  allI _ λ p → allI _ λ x → allI _ λ d → impI (exE h0 λ k → exI _ (Succ (‵ k)) (E-step⁺ h0))

-- The order.

l-atom-proved : [] ⊩ put l-atom
l-atom-proved =
  allI _ λ x → allI _ λ y → impI (exE h0 λ _ → exE h0 λ _ →
    L-shape⁻ h0 λ b a → exI _ (‵ b) (exI _ (‵ a) (≡sym h0)))

l-left-proved : [] ⊩ put l-left
l-left-proved =
  allI _ λ x → allI _ λ b → allI _ λ a → impI (exE h0 λ k → exE h0 λ w →
    exI _ (Succ (‵ k)) (exI _ (Nil ∙ ‵ w) (L-left⁺ h0)))

l-here-proved : [] ⊩ put l-here
l-here-proved = allI _ λ b → allI _ λ a → exI _ Zero (exI _ Nil L-here⁺)

-- What the walk from b with an exponent below a reaches continues b with
-- an exponent below a: by induction on the count of its steps.
walk-motive : Name → Name → Fm 1
walk-motive b a =
  All (All (All (Imp (checks (# 1F) (asked TA (# 2F ∙ (‵ b ∙ (‵ a ∙ (# 3F ∙ # 0F))))))
    (Ex (And (Lᵖ (# 0F) (‵ a)) (Eᵖ (‵ b ∙ # 0F) (# 3F)))))))

walked : ∀ {Γ} b a → Γ ⊩ All (walk-motive b a)
walked {Γ} b a = induct M atoms pairs
  where
    M = walk-motive b a

    atoms : ∀ y → instantiate (‵ y) notPair ∷ Γ ⊩ instantiate (‵ y) M
    atoms y =
      allI _ λ x → allI _ λ j → allI _ λ w → impI
        (A-atom⁻ h1 h0 λ x′ d j′ →
          exI _ (‵ d) (andI (exI _ (‵ j′) (exI _ (‵ w) (andE2 (andE2 h0))))
            (exI _ Zero (payload (right (‵ b ∙ ‵ d) (≡trans (left (‵ d) (≡sym (andE1 (andE2 h0)))) (andE1 h0)))
              E-refl⁺))))

    pairs : ∀ l r → instantiate (‵ r) M ∷ instantiate (‵ l) M ∷ Γ ⊩ instantiate (‵ l ∙ ‵ r) M
    pairs l r =
      allI _ λ x → allI _ λ j → allI _ λ w → impI
        (A-pair⁻ h0 λ x′ d j′ →
          exE (impE (h2 · ‵ x′ · ‵ j′ · ‵ w) (andE2 h0)) λ d₀ →
          exI _ (‵ d₀) (andI (andE1 h0)
            (exE (andE2 h0) λ k →
              exI _ (Succ (‵ k)) (payload (right (‵ b ∙ ‵ d₀) (andE1 h2)) (E-step⁺ h0)))))

l-pair-proved : [] ⊩ put l-pair
l-pair-proved =
  allI _ λ x → allI _ λ b → allI _ λ a → impI (exE h0 λ _ → exE h0 λ _ →
    L-pair⁻ h0
      (orI2 (orI1 h0))
      (λ j w → orI1 (exI _ (‵ j) (exI _ (‵ w) h0)))
      λ j w → orI2 (orI2 (A-shape⁻ h0 λ c w′ → impE (walked b a · ‵ c · ‵ x · ‵ j · ‵ w′) h0)))

-- What continues b ∙ d, for d below a, the walk from b with d reaches: by
-- induction on what continues b ∙ d.
reach-motive : Name → Name → Name → Name → Fm 1
reach-motive b d a w =
  Imp (Eᵖ (‵ b ∙ ‵ d) (# 0F)) (Ex (Ex (checks (# 1F) (asked TA (# 2F ∙ (‵ b ∙ (‵ a ∙ (# 0F ∙ ‵ w))))))))

reached : ∀ {Γ} k b d a w → Γ ⊩ Chk (‵ k) TL (‵ d ∙ (‵ a ∙ ‵ w)) → Γ ⊩ All (reach-motive b d a w)
reached {Γ} k b d a w below = induct M atoms pairs
  where
    M = reach-motive b d a w

    atoms : ∀ y → instantiate (‵ y) notPair ∷ Γ ⊩ instantiate (‵ y) M
    atoms y =
      impI (exE h0 λ _ → E-shape⁻ h0 (botE (not-pair h3 h0)) λ _ _ → botE (not-pair h3 (≡sym h0)))

    pairs : ∀ l r → instantiate (‵ r) M ∷ instantiate (‵ l) M ∷ Γ ⊩ instantiate (‵ l ∙ ‵ r) M
    pairs l r =
      impI (orE (impE (cite e-pair-proved · (‵ b ∙ ‵ d) · ‵ l · ‵ r) h0)
        (exI _ (Succ (‵ k)) (exI _ Nil
          (payload (left (‵ b ∙ (‵ a ∙ (Nil ∙ ‵ w))) (≡sym h0))
            (A-base⁺ (weak (λ m → there (there (there (there m)))) below)))))
        (exE (impE h3 h0) λ j → exE h0 λ c → exI _ (Succ (‵ j)) (exI _ (Nil ∙ ‵ c) (A-step⁺ h0))))

l-right-proved : [] ⊩ put l-right
l-right-proved =
  allI _ λ x → allI _ λ b → allI _ λ a → allI _ λ d → impI (impI
    (exE h1 λ k → exE h0 λ w →
      exE (impE (reached k b d a w h0 · ‵ x) h2) λ j → exE h0 λ c →
      exI _ (Succ (‵ j)) (exI _ ((Nil ∙ Nil) ∙ (‵ c ∙ ‵ w)) (L-after⁺ h0))))

-- All of them.

equations-proved : [] ⊩ Equations
equations-proved =
  andI n-nil-proved (andI n-left-proved (andI n-right-proved (andI n-bound-proved (andI n-one-proved
    (andI l-atom-proved (andI l-pair-proved (andI l-left-proved (andI l-here-proved (andI l-right-proved
      (andI e-atom-proved (andI e-pair-proved e-step-proved)))))))))))

private
  -- Said of any proof, so that no proof is computed.
  as-proof : ∀ {p} → [] ⊩ p → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ p)
  as-proof d = closed d

  as-derivation : ∀ {p} → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ p) → [] ⊩ p
  as-derivation (π , used , checked) = proved π [] used checked λ ()

-- The logic with evaluation proves transfinite induction along the
-- program's order below each ω_k, from nothing.
lower-bound-with-evaluation :
  ∀ k p₀ → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ TI (Program-below k) p₀)
lower-bound-with-evaluation k p₀ = as-proof (impE (as-derivation (from-equations k p₀)) equations-proved)

-- Of the three equations Gentzen's proof does not use, two: a notation is
-- Nil or a pair, and p continues p.

n-atom-proved : [] ⊩ put n-atom
n-atom-proved =
  allI _ λ x → impI (exE h0 λ _ → exE h0 λ _ →
    N-shape⁻ h0 (orI1 h0) λ y z → orI2 (exI _ (‵ y) (exI _ (‵ z) (≡sym h0))))

e-refl-proved : [] ⊩ put e-refl
e-refl-proved = allI _ λ p → exI _ Zero E-refl⁺

-- So the equations are true in the model of the kernel (`Consistency`).

module Kernel = Semantics Evalᵣ Typeᴹ Memberᴹ

private
  true-of : ∀ {p} → [] ⊩ p → ∀ η → Kernel.⟦ p ⟧ η
  true-of (proved π [] _ accepted _) η = Consistency.checked π accepted .Consistency.wherever η []
  true-of (proved π (h ∷ g) _ _ among) η with among (here refl)
  ... | ()

equations-true : ∀ η → Kernel.⟦ Equations ⟧ η
equations-true = true-of equations-proved
