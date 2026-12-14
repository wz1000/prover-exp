{-# OPTIONS --safe #-}

-- How each form of code evaluates, proved in the logic with evaluation by
-- folding the way of evaluating it into an atom of evaluation.
module Base.Programs.Folded where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F; 7F; 8F)
open import Data.List using ([])
open import Relation.Binary.PropositionalEquality using (refl)

open import Shared.Kernel.Syntax as Syntax
open import Base.Programs.Unfolded as Unfolded

private
  All⁸ : Fm 8 → Fm 0
  All⁸ p = All⁷ (All p)

  All⁹ : Fm 9 → Fm 0
  All⁹ p = All⁸ (All p)

Quote-fwd : Fm 0
Quote-fwd = All³ (Eval (# 2F) (# 1F) (CQuote (# 0F)) (# 0F))

quote-fwd : [] ⊩ Quote-fwd
quote-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl
    (foldₑ _ refl (orI2 (orI2 (orI1 (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂)
      (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (refl′ _)))))))))))))

Var-here-fwd : Fm 0
Var-here-fwd = All³ (Eval (# 2F) (# 1F ∙ # 0F) (CVar Zero) (# 1F))

var-here-fwd : [] ⊩ Var-here-fwd
var-here-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl
    (foldₑ _ refl (orI1 (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂)
      (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (refl′ _)))))))))))

Var-there-fwd : Fm 0
Var-there-fwd =
  All⁵ (Imp (Eval (# 4F) (# 2F) (CVar (# 1F)) (# 0F)) (Eval (# 4F) (# 3F ∙ # 2F) (CVar (Succ (# 1F))) (# 0F)))

var-there-fwd : [] ⊩ Var-there-fwd
var-there-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (impI
    (foldₑ _ refl (orI2 (orI1 (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄)
      (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) h0)))))))))))))))))

Pair-fwd : Fm 0
Pair-fwd =
  All⁶ (Imp (Eval (# 5F) (# 4F) (# 3F) (# 1F))
    (Imp (Eval (# 5F) (# 4F) (# 2F) (# 0F)) (Eval (# 5F) (# 4F) (CPair (# 3F) (# 2F)) (# 1F ∙ # 0F))))

pair-fwd : [] ⊩ Pair-fwd
pair-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
    (impI (impI
      (foldₑ _ refl (orI2 (orI2 (orI2 (orI1
        (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄) (exI _ (‵ o₅)
          (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI h1 h0)))))))))))))))))))))))

App-fwd : Fm 0
App-fwd =
  All⁸ (Imp (Eval (# 7F) (# 6F) (# 5F) (Clo (# 3F) (# 2F)))
    (Imp (Eval (# 7F) (# 6F) (# 4F) (# 1F))
      (Imp (Eval (# 7F) (# 1F ∙ # 3F) (# 2F) (# 0F)) (Eval (Succ (# 7F)) (# 6F) (CApp (# 5F) (# 4F)) (# 0F)))))

app-fwd : [] ⊩ App-fwd
app-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
    (all o₆ refl refl (all i₀ refl refl (impI (impI (impI
      (foldₑ _ refl (orI2 (orI2 (orI2 (orI2 (orI2 (orI1
        (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄) (exI _ (‵ o₅) (exI _ (‵ o₆) (exI _ (‵ i₀)
          (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI h2 (andI h1 h0)))))))))))))))))))))))))))))))

Split-pair-fwd : Fm 0
Split-pair-fwd =
  All⁸ (Imp (Eval (# 7F) (# 6F) (# 5F) (# 1F ∙ # 0F))
    (Imp (Eval (# 7F) (# 1F ∙ # 0F ∙ # 6F) (# 4F) (# 2F)) (Eval (# 7F) (# 6F) (CSplit (# 5F) (# 4F) (# 3F)) (# 2F))))

split-pair-fwd : [] ⊩ Split-pair-fwd
split-pair-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
    (all o₆ refl refl (all i₀ refl refl (impI (impI
      (foldₑ _ refl (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI1
        (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄) (exI _ (‵ o₆) (exI _ (‵ i₀) (exI _ (‵ o₅)
          (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI h1 h0)))))))))))))))))))))))))))))))

Split-atom-fwd : Fm 0
Split-atom-fwd =
  All⁷ (Imp (Eval (# 6F) (# 5F) (# 4F) (# 0F))
    (Imp (instantiateWith (# 0F) notPair)
      (Imp (Eval (# 6F) (# 5F) (# 2F) (# 1F)) (Eval (# 6F) (# 5F) (CSplit (# 4F) (# 3F) (# 2F)) (# 1F)))))

split-atom-fwd : [] ⊩ Split-atom-fwd
split-atom-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
    (all o₆ refl refl (impI (impI (impI
      (foldₑ _ refl (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI1
        (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄) (exI _ (‵ o₆) (exI _ (‵ o₅)
          (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI h2 (andI h1 h0))))))))))))))))))))))))))))))))

Eq-same-fwd : Fm 0
Eq-same-fwd =
  All⁸ (Imp (Eval (# 7F) (# 6F) (# 5F) (# 0F))
    (Imp (Eval (# 7F) (# 6F) (# 4F) (# 0F))
      (Imp (Eval (# 7F) (# 6F) (# 3F) (# 1F)) (Eval (# 7F) (# 6F) (CEq (# 5F) (# 4F) (# 3F) (# 2F)) (# 1F)))))

eq-same-fwd : [] ⊩ Eq-same-fwd
eq-same-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
    (all o₆ refl refl (all i₀ refl refl (impI (impI (impI
      (foldₑ _ refl (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI1
        (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄) (exI _ (‵ o₅) (exI _ (‵ i₀) (exI _ (‵ o₆)
          (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI h2 (andI h1 h0)))))))))))))))))))))))))))))))))))

Eq-different-fwd : Fm 0
Eq-different-fwd =
  All⁹ (Imp (Eval (# 8F) (# 7F) (# 6F) (# 1F))
    (Imp (Eval (# 8F) (# 7F) (# 5F) (# 0F))
      (Imp (Imp (Equal (# 1F) (# 0F)) Bot)
        (Imp (Eval (# 8F) (# 7F) (# 3F) (# 2F)) (Eval (# 8F) (# 7F) (CEq (# 6F) (# 5F) (# 4F) (# 3F)) (# 2F))))))

eq-different-fwd : [] ⊩ Eq-different-fwd
eq-different-fwd =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
    (all o₆ refl refl (all i₀ refl refl (all i₁ refl refl (impI (impI (impI (impI
      (foldₑ _ refl (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2 (orI2
        (exI _ (‵ o₀) (exI _ (‵ o₁) (exI _ (‵ o₂) (exI _ (‵ o₃) (exI _ (‵ o₄) (exI _ (‵ o₅) (exI _ (‵ i₀) (exI _ (‵ i₁)
          (exI _ (‵ o₆)
          (andI (refl′ _) (andI (refl′ _) (andI (refl′ _) (andI (refl′ _)
            (andI h3 (andI h2 (andI h1 h0)))))))))))))))))))))))))))))))))))))))
