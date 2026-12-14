{-# OPTIONS --safe #-}

-- What the evaluation of the other forms of code comes to, proved in the
-- logic with evaluation: an application, a pair, a quotation, a variable,
-- and code of no form, which does not evaluate.
module Shared.ProofTheory.Applied where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F; 7F; 8F)
open import Data.List using ([])
open import Relation.Binary.PropositionalEquality using (refl)

open import Shared.Kernel.Syntax as Syntax
open import Base.Programs.Unfolded as Unfolded

-- An application: the function a closure, the body evaluated, one level
-- down, with the argument put before what the closure keeps.

App-inv : Fm 0
App-inv =
  All⁵ (Imp (Eval (# 4F) (# 3F) (CApp (# 2F) (# 1F)) (# 0F))
    (Ex (Ex (Ex (Ex (And (Eval (# 3F) (# 7F) (# 6F) (Clo (# 2F) (# 1F)))
      (And (Eval (# 3F) (# 7F) (# 5F) (# 0F)) (Eval (# 3F) (# 0F ∙ # 2F) (# 1F) (# 4F)))))))))

app-inv : [] ⊩ App-inv
app-inv =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (exI _ (‵ i₀) (exI _ (‵ i₄) (exI _ (‵ i₅) (exI _ (‵ i₆) (andI
            (eval-eq (refl′ _) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))) (refl′ _) (andE1 (∧₄ h0)))
            (andI
              (eval-eq (refl′ _) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (pairInj2 (∧₂ h0))))) (refl′ _)
                (andE1 (andE2 (∧₄ h0))))
              (eval-eq (refl′ _) (refl′ _) (refl′ _) (≡sym (∧₃ h0)) (andE2 (andE2 (∧₄ h0)))))))))))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (other h0 refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (other h0 refl))))))))))))))))))))))))))

-- A pair: the pair of the values of its halves.

Pair-inv : Fm 0
Pair-inv =
  All⁵ (Imp (Eval (# 4F) (# 3F) (CPair (# 2F) (# 1F)) (# 0F))
    (Ex (Ex (And (Equal (# 2F) (# 1F ∙ # 0F)) (And (Eval (# 6F) (# 5F) (# 4F) (# 1F)) (Eval (# 6F) (# 5F) (# 3F) (# 0F)))))))

pair-inv : [] ⊩ Pair-inv
pair-inv =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl
          (exI _ (‵ i₄) (exI _ (‵ i₅) (andI (∧₃ h0) (andI
            (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))) (refl′ _) (andE1 (∧₄ h0)))
            (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (pairInj2 (∧₂ h0))))) (refl′ _)
              (andE2 (∧₄ h0))))))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (other h0 refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (other h0 refl))))))))))))))))))))))))))

-- A quotation: what it quotes.

Quote-inv : Fm 0
Quote-inv = All⁴ (Imp (Eval (# 3F) (# 2F) (CQuote (# 1F)) (# 0F)) (Equal (# 0F) (# 1F)))

quote-inv : [] ⊩ Quote-inv
quote-inv =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl
        (≡trans (andE2 (andE2 (andE2 h0))) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (other h0 refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (other h0 refl)))))))))))))))))))))))))

-- A variable: the first of the environment, or one of the rest.

Var-here : Fm 0
Var-here = All⁴ (Imp (Eval (# 3F) (# 2F ∙ # 1F) (CVar Zero) (# 0F)) (Equal (# 0F) (# 2F)))

var-here : [] ⊩ Var-here
var-here =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl
        (≡trans (andE2 (andE2 (andE2 h0))) (≡sym (pairInj1 (∧₁ h0))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (botE (clash (pairInj1 (pairInj2 (∧₂ h0))) refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (other h0 refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (other h0 refl)))))))))))))))))))))))))

Var-there : Fm 0
Var-there = All⁵ (Imp (Eval (# 4F) (# 3F ∙ # 2F) (CVar (Succ (# 1F))) (# 0F)) (Eval (# 4F) (# 2F) (CVar (# 1F)) (# 0F)))

var-there : [] ⊩ Var-there
var-there =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl
        (botE (clash (pairInj1 (pairInj2 (∧₂ h0))) refl))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl
          (eval-eq (≡sym (∧₀ h0)) (≡sym (pairInj2 (∧₁ h0)))
            (right (atom "Var") (left Nil (≡sym (pairInj2 (pairInj1 (pairInj2 (∧₂ h0)))))))
            (≡sym (∧₃ h0)) (∧₄ h0))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (other h0 refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (other h0 refl))))))))))))))))))))))))))

-- Code of no form: it does not evaluate.

Stuck-inv : Fm 0
Stuck-inv = All³ (Imp (Eval (# 2F) (# 1F) (atom "Stuck") (# 0F)) Bot)

stuck-inv : [] ⊩ Stuck-inv
stuck-inv =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (botE (clash (∧₂ h0) refl))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (botE (clash (∧₂ h0) refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (botE (clash (∧₂ h0) refl))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (botE (clash (∧₂ h0) refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (botE (clash (∧₂ h0) refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (botE (clash (∧₂ h0) refl)))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (botE (clash (∧₂ h0) refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (botE (clash (∧₂ h0) refl)))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (botE (clash (∧₂ h0) refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (botE (clash (∧₂ h0) refl)))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (botE (clash (∧₂ h0) refl)))))))))))))))))))))))))
