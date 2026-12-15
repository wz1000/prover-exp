{-# OPTIONS --safe #-}

-- The definitions here, held to the kernel's.
--
-- This file is written by the kernel's tests (test/AgdaSpec.hs), which
-- fail if it is not what they would write. Each statement is of what
-- the kernel computes: a predicate unfolded at some arguments; what
-- the evaluator returns with just enough steps and with one too few;
-- or what the checker makes of a proof, one that it accepts for each
-- rule and one that it refuses for each way a rule can be misapplied.
-- That the definitions here compute the same is what is checked.
module Shared.Agreement.Agreement where

open import Data.Fin using (Fin)
open import Data.Fin.Patterns
open import Data.Integer using (+_; -[1+_])
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Kernel.Definition as Definition using (unfold)
open import Shared.Evaluation.Evaluator as Evaluator using (eval)
open import Shared.Kernel.Names as Names
import Shared.Kernel.Bundle as B
open import Shared.Kernel.Rules using (withoutMP)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Syntax as Syntax

private
  variable
    n : ℕ

  ` : String → Tm n
  ` x = var (free (named x))

  # : Fin n → Tm n
  # i = var (bound i)

_ :
  unfold Evaluates (` "k" ∷ ` "u" ∙ ` "r" ∷ atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil" ∷ ` "v" ∷ [])
    ≡
      (Or
        (Ex
          (Ex
            (Ex
              (And
                (Equal (` "k") (# 2F))
                (And
                  (Equal (` "u" ∙ ` "r") (# 1F ∙ # 0F))
                  (And
                    (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Var" ∙ atom "Z" ∙ atom "Nil"))
                    (Equal (` "v") (# 1F))))))))
        (Or
          (Ex
            (Ex
              (Ex
                (Ex
                  (Ex
                    (And
                      (Equal (` "k") (# 4F))
                      (And
                        (Equal (` "u" ∙ ` "r") (# 3F ∙ # 2F))
                        (And
                          (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Var" ∙ (atom "S" ∙ # 1F) ∙ atom "Nil"))
                          (And
                            (Equal (` "v") (# 0F))
                            (Atomic Evaluates (# 4F ∷ # 2F ∷ atom "Var" ∙ # 1F ∙ atom "Nil" ∷ # 0F ∷ [])))))))))))
          (Or
            (Ex
              (Ex
                (Ex
                  (And
                    (Equal (` "k") (# 2F))
                    (And
                      (Equal (` "u" ∙ ` "r") (# 1F))
                      (And
                        (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Quote" ∙ # 0F ∙ atom "Nil"))
                        (Equal (` "v") (# 0F))))))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (` "k") (# 5F))
                            (And
                              (Equal (` "u" ∙ ` "r") (# 4F))
                              (And
                                (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Pair" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                                (And
                                  (Equal (` "v") (# 1F ∙ # 0F))
                                  (And
                                    (Atomic Evaluates (# 5F ∷ # 4F ∷ # 3F ∷ # 1F ∷ []))
                                    (Atomic Evaluates (# 5F ∷ # 4F ∷ # 2F ∷ # 0F ∷ [])))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (` "k") (# 4F))
                            (And
                              (Equal (` "u" ∙ ` "r") (# 3F))
                              (And
                                (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Lam" ∙ # 2F ∙ # 1F ∙ atom "Nil"))
                                (And
                                  (Equal (` "v") (atom "Clo" ∙ # 0F ∙ # 1F ∙ atom "Nil"))
                                  (Atomic Evaluates (# 4F ∷ # 3F ∷ # 2F ∷ # 0F ∷ [])))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (Ex
                                  (And
                                    (Equal (` "k") (atom "S" ∙ # 7F))
                                    (And
                                      (Equal (` "u" ∙ ` "r") (# 6F))
                                      (And
                                        (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "App" ∙ # 5F ∙ # 4F ∙ atom "Nil"))
                                        (And
                                          (Equal (` "v") (# 0F))
                                          (And
                                            (Atomic Evaluates (# 7F ∷ # 6F ∷ # 5F ∷ atom "Clo" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                                            (And
                                              (Atomic Evaluates (# 7F ∷ # 6F ∷ # 4F ∷ # 1F ∷ []))
                                              (Atomic Evaluates (# 7F ∷ # 1F ∙ # 3F ∷ # 2F ∷ # 0F ∷ []))))))))))))))))
                  (Or
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (` "k") (# 5F))
                                  (And
                                    (Equal (` "u" ∙ ` "r") (# 4F))
                                    (And
                                      (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Let" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                                      (And
                                        (Equal (` "v") (# 0F))
                                        (And
                                          (Atomic Evaluates (# 5F ∷ # 4F ∷ # 3F ∷ # 1F ∷ []))
                                          (Atomic Evaluates (# 5F ∷ # 1F ∙ # 4F ∷ # 2F ∷ # 0F ∷ [])))))))))))))
                    (Or
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (Ex
                                  (Ex
                                    (Ex
                                      (And
                                        (Equal (` "k") (# 7F))
                                        (And
                                          (Equal (` "u" ∙ ` "r") (# 6F))
                                          (And
                                            (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Split" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil"))
                                            (And
                                              (Equal (` "v") (# 0F))
                                              (And
                                                (Atomic Evaluates (# 7F ∷ # 6F ∷ # 5F ∷ # 2F ∙ # 1F ∷ []))
                                                (Atomic Evaluates (# 7F ∷ # 2F ∙ # 1F ∙ # 6F ∷ # 4F ∷ # 0F ∷ [])))))))))))))))
                      (Or
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (Ex
                                  (Ex
                                    (Ex
                                      (And
                                        (Equal (` "k") (# 6F))
                                        (And
                                          (Equal (` "u" ∙ ` "r") (# 5F))
                                          (And
                                            (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Split" ∙ # 4F ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                                            (And
                                              (Equal (` "v") (# 0F))
                                              (And
                                                (Atomic Evaluates (# 6F ∷ # 5F ∷ # 4F ∷ # 1F ∷ []))
                                                (And
                                                  (All
                                                    (All
                                                      (Imp
                                                        (Equal (# 3F) (# 1F ∙ # 0F))
                                                        Bot)))
                                                  (Atomic Evaluates (# 6F ∷ # 5F ∷ # 2F ∷ # 0F ∷ [])))))))))))))))
                        (Or
                          (Ex
                            (Ex
                              (Ex
                                (Ex
                                  (Ex
                                    (Ex
                                      (Ex
                                        (Ex
                                          (And
                                            (Equal (` "k") (# 7F))
                                            (And
                                              (Equal (` "u" ∙ ` "r") (# 6F))
                                              (And
                                                (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Eq" ∙ # 5F ∙ # 4F ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                                                (And
                                                  (Equal (` "v") (# 0F))
                                                  (And
                                                    (Atomic Evaluates (# 7F ∷ # 6F ∷ # 5F ∷ # 1F ∷ []))
                                                    (And
                                                      (Atomic Evaluates (# 7F ∷ # 6F ∷ # 4F ∷ # 1F ∷ []))
                                                      (Atomic Evaluates (# 7F ∷ # 6F ∷ # 3F ∷ # 0F ∷ []))))))))))))))))
                          (Ex
                            (Ex
                              (Ex
                                (Ex
                                  (Ex
                                    (Ex
                                      (Ex
                                        (Ex
                                          (Ex
                                            (And
                                              (Equal (` "k") (# 8F))
                                              (And
                                                (Equal (` "u" ∙ ` "r") (# 7F))
                                                (And
                                                  (Equal (atom "App" ∙ ` "f" ∙ atom "A" ∙ atom "Nil") (atom "Eq" ∙ # 6F ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil"))
                                                  (And
                                                    (Equal (` "v") (# 0F))
                                                    (And
                                                      (Atomic Evaluates (# 8F ∷ # 7F ∷ # 6F ∷ # 2F ∷ []))
                                                      (And
                                                        (Atomic Evaluates (# 8F ∷ # 7F ∷ # 5F ∷ # 1F ∷ []))
                                                        (And
                                                          (Imp
                                                            (Equal (# 2F) (# 1F))
                                                            Bot)
                                                          (Atomic Evaluates (# 8F ∷ # 7F ∷ # 3F ∷ # 0F ∷ []))))))))))))))))))))))))))))
_ = refl

_ :
  unfold (SameType (+ 0)) (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil" ∷ ` "t'" ∷ [])
    ≡
      (Or
        (And
          (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Nat"))
          (Equal (` "t'") (atom "Nat")))
        (Or
          (And
            (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Tree"))
            (Equal (` "t'") (atom "Tree")))
          (Or
            (Ex
              (Ex
                (Ex
                  (Ex
                    (And
                      (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                      (And
                        (Equal (` "t'") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                        (And
                          (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                          (All
                            (All
                              (Imp
                                (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                (Ex
                                  (Ex
                                    (And
                                      (Ex
                                        (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                        (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (` "t'") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                          (And
                            (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                            (All
                              (All
                                (Imp
                                  (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                  (Ex
                                    (Ex
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (` "t'") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                            (And
                              (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                            (And
                              (Equal (` "t'") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                              (And
                                (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                              (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (And
                                (Equal (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil"))
                                (And
                                  (Equal (` "t'") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                                  (And
                                    (Atomic (SameType (+ 0)) (# 5F ∷ # 2F ∷ []))
                                    (And
                                      (Or
                                        (Atomic (SameMember (+ 0)) (# 5F ∷ # 4F ∷ # 1F ∷ []))
                                        (Equal (# 4F) (# 1F)))
                                      (Or
                                        (Atomic (SameMember (+ 0)) (# 5F ∷ # 3F ∷ # 0F ∷ []))
                                        (Equal (# 3F) (# 0F)))))))))))))))))))
_ = refl

_ :
  unfold (SameType (+ 2)) (` "a" ∷ ` "b" ∷ [])
    ≡
      (Or
        (And
          (Equal (` "a") (atom "Nat"))
          (Equal (` "b") (atom "Nat")))
        (Or
          (And
            (Equal (` "a") (atom "Tree"))
            (Equal (` "b") (atom "Tree")))
          (Or
            (Ex
              (Ex
                (Ex
                  (Ex
                    (And
                      (Equal (` "a") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                      (And
                        (Equal (` "b") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                        (And
                          (Atomic (SameType (+ 2)) (# 3F ∷ # 1F ∷ []))
                          (All
                            (All
                              (Imp
                                (Atomic (SameMember (+ 2)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                (Ex
                                  (Ex
                                    (And
                                      (Ex
                                        (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                        (Atomic (SameType (+ 2)) (# 1F ∷ # 0F ∷ []))))))))))))))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (` "a") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (` "b") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                          (And
                            (Atomic (SameType (+ 2)) (# 3F ∷ # 1F ∷ []))
                            (All
                              (All
                                (Imp
                                  (Atomic (SameMember (+ 2)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                  (Ex
                                    (Ex
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameType (+ 2)) (# 1F ∷ # 0F ∷ []))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (` "a") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (` "b") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                            (And
                              (Atomic (SameType (+ 2)) (# 3F ∷ # 1F ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember (+ 2)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameType (+ 2)) (# 1F ∷ # 0F ∷ []))))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (` "a") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                            (And
                              (Equal (` "b") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                              (And
                                (Atomic (SameType (+ 2)) (# 3F ∷ # 1F ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember (+ 2)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                              (Atomic (SameType (+ 2)) (# 1F ∷ # 0F ∷ []))))))))))))))))
                  (Or
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (` "a") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "b") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                                    (And
                                      (Atomic (SameType (+ 2)) (# 5F ∷ # 2F ∷ []))
                                      (And
                                        (Or
                                          (Atomic (SameMember (+ 2)) (# 5F ∷ # 4F ∷ # 1F ∷ []))
                                          (Equal (# 4F) (# 1F)))
                                        (Or
                                          (Atomic (SameMember (+ 2)) (# 5F ∷ # 3F ∷ # 0F ∷ []))
                                          (Equal (# 3F) (# 0F)))))))))))))
                    (Or
                      (And
                        (Equal (` "a") (atom "U" ∙ atom "Z" ∙ atom "Nil"))
                        (Equal (` "b") (atom "U" ∙ atom "Z" ∙ atom "Nil")))
                      (Or
                        (And
                          (Equal (` "a") (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil"))
                          (Equal (` "b") (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil")))
                        (Ex
                          (Ex
                            (And
                              (Equal (` "a") (# 1F))
                              (And
                                (Equal (` "b") (# 0F))
                                (Atomic (SameType (+ 1)) (# 1F ∷ # 0F ∷ [])))))))))))))))
_ = refl

_ :
  unfold (SameType -[1+ 0 ]) (` "a" ∷ ` "b" ∷ [])
    ≡
      (Or
        (And
          (Equal (` "a") (atom "Nat"))
          (Equal (` "b") (atom "Nat")))
        (Or
          (And
            (Equal (` "a") (atom "Tree"))
            (Equal (` "b") (atom "Tree")))
          (Or
            (Ex
              (Ex
                (Ex
                  (Ex
                    (And
                      (Equal (` "a") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                      (And
                        (Equal (` "b") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                        (And
                          (Atomic (SameType -[1+ 0 ]) (# 3F ∷ # 1F ∷ []))
                          (All
                            (All
                              (Imp
                                (Atomic (SameMember -[1+ 0 ]) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                (Ex
                                  (Ex
                                    (And
                                      (Ex
                                        (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                        (Atomic (SameType -[1+ 0 ]) (# 1F ∷ # 0F ∷ []))))))))))))))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (` "a") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (` "b") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                          (And
                            (Atomic (SameType -[1+ 0 ]) (# 3F ∷ # 1F ∷ []))
                            (All
                              (All
                                (Imp
                                  (Atomic (SameMember -[1+ 0 ]) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                  (Ex
                                    (Ex
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameType -[1+ 0 ]) (# 1F ∷ # 0F ∷ []))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (` "a") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (` "b") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                            (And
                              (Atomic (SameType -[1+ 0 ]) (# 3F ∷ # 1F ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember -[1+ 0 ]) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameType -[1+ 0 ]) (# 1F ∷ # 0F ∷ []))))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (` "a") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                            (And
                              (Equal (` "b") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                              (And
                                (Atomic (SameType -[1+ 0 ]) (# 3F ∷ # 1F ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember -[1+ 0 ]) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                              (Atomic (SameType -[1+ 0 ]) (# 1F ∷ # 0F ∷ []))))))))))))))))
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (And
                                (Equal (` "a") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil"))
                                (And
                                  (Equal (` "b") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                                  (And
                                    (Atomic (SameType -[1+ 0 ]) (# 5F ∷ # 2F ∷ []))
                                    (And
                                      (Or
                                        (Atomic (SameMember -[1+ 0 ]) (# 5F ∷ # 4F ∷ # 1F ∷ []))
                                        (Equal (# 4F) (# 1F)))
                                      (Or
                                        (Atomic (SameMember -[1+ 0 ]) (# 5F ∷ # 3F ∷ # 0F ∷ []))
                                        (Equal (# 3F) (# 0F)))))))))))))))))))
_ = refl

_ :
  unfold (SameMember (+ 0)) (` "c" ∷ ` "a" ∙ ` "a'" ∷ ` "w" ∷ [])
    ≡
      (Or
        (And
          (Equal (` "c") (atom "Nat"))
          (And
            (Equal (` "a" ∙ ` "a'") (atom "Z"))
            (Equal (` "w") (atom "Z"))))
        (Or
          (Ex
            (Ex
              (And
                (Equal (` "c") (atom "Nat"))
                (And
                  (Equal (` "a" ∙ ` "a'") (atom "S" ∙ # 1F))
                  (And
                    (Equal (` "w") (atom "S" ∙ # 0F))
                    (Atomic (SameMember (+ 0)) (atom "Nat" ∷ # 1F ∷ # 0F ∷ [])))))))
          (Or
            (Ex
              (And
                (Equal (` "c") (atom "Tree"))
                (And
                  (Equal (` "a" ∙ ` "a'") (# 0F))
                  (Equal (` "w") (# 0F)))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (` "c") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (` "a" ∙ ` "a'") (# 1F))
                          (And
                            (Equal (` "w") (# 0F))
                            (And
                              (Atomic (SameType (+ 0)) (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 8F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 3F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                              (And
                                                (Ex
                                                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                                (Atomic (SameMember (+ 0)) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (` "c") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (` "a" ∙ ` "a'") (# 1F))
                            (And
                              (Equal (` "w") (# 0F))
                              (And
                                (Atomic (SameType (+ 0)) (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameMember (+ 0)) (# 0F ∷ # 4F ∷ # 3F ∷ [])))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (` "c") (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "a" ∙ ` "a'") (# 4F ∙ # 3F))
                                    (And
                                      (Equal (` "w") (# 2F ∙ # 1F))
                                      (And
                                        (Atomic (SameType (+ 0)) (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember (+ 0)) (# 6F ∷ # 4F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameMember (+ 0)) (# 0F ∷ # 3F ∷ # 1F ∷ [])))))))))))))))
                  (Or
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (` "c") (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "a" ∙ ` "a'") (# 3F))
                                    (And
                                      (Equal (` "w") (# 2F))
                                      (And
                                        (Atomic (SameType (+ 0)) (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember (+ 0)) (# 5F ∷ # 3F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (Atomic (SameMember (+ 0)) (# 1F ∷ # 0F ∷ # 0F ∷ []))))))))))))))
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (` "c") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                            (And
                              (Equal (` "a" ∙ ` "a'") (atom "Refl"))
                              (And
                                (Equal (` "w") (atom "Refl"))
                                (And
                                  (Atomic (SameType (+ 0)) (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ []))
                                  (Atomic (SameMember (+ 0)) (# 2F ∷ # 1F ∷ # 0F ∷ []))))))))))))))))
_ = refl

_ :
  unfold (SameMember (+ 2)) (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil" ∷ ` "x" ∷ ` "y" ∷ [])
    ≡
      (Or
        (And
          (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Nat"))
          (And
            (Equal (` "x") (atom "Z"))
            (Equal (` "y") (atom "Z"))))
        (Or
          (Ex
            (Ex
              (And
                (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Nat"))
                (And
                  (Equal (` "x") (atom "S" ∙ # 1F))
                  (And
                    (Equal (` "y") (atom "S" ∙ # 0F))
                    (Atomic (SameMember (+ 2)) (atom "Nat" ∷ # 1F ∷ # 0F ∷ [])))))))
          (Or
            (Ex
              (And
                (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Tree"))
                (And
                  (Equal (` "x") (# 0F))
                  (Equal (` "y") (# 0F)))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (` "x") (# 1F))
                          (And
                            (Equal (` "y") (# 0F))
                            (And
                              (Atomic (SameType (+ 2)) (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember (+ 2)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 8F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 3F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                              (And
                                                (Ex
                                                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                                (Atomic (SameMember (+ 2)) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (` "x") (# 1F))
                            (And
                              (Equal (` "y") (# 0F))
                              (And
                                (Atomic (SameType (+ 2)) (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember (+ 2)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameMember (+ 2)) (# 0F ∷ # 4F ∷ # 3F ∷ [])))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "x") (# 4F ∙ # 3F))
                                    (And
                                      (Equal (` "y") (# 2F ∙ # 1F))
                                      (And
                                        (Atomic (SameType (+ 2)) (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember (+ 2)) (# 6F ∷ # 4F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameMember (+ 2)) (# 0F ∷ # 3F ∷ # 1F ∷ [])))))))))))))))
                  (Or
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "x") (# 3F))
                                    (And
                                      (Equal (` "y") (# 2F))
                                      (And
                                        (Atomic (SameType (+ 2)) (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember (+ 2)) (# 5F ∷ # 3F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (Atomic (SameMember (+ 2)) (# 1F ∷ # 0F ∷ # 0F ∷ []))))))))))))))
                    (Or
                      (Ex
                        (Ex
                          (Ex
                            (And
                              (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                              (And
                                (Equal (` "x") (atom "Refl"))
                                (And
                                  (Equal (` "y") (atom "Refl"))
                                  (And
                                    (Atomic (SameType (+ 2)) (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ []))
                                    (Atomic (SameMember (+ 2)) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))
                      (Or
                        (Ex
                          (Ex
                            (And
                              (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "U" ∙ atom "Z" ∙ atom "Nil"))
                              (And
                                (Equal (` "x") (# 1F))
                                (And
                                  (Equal (` "y") (# 0F))
                                  (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))
                        (Or
                          (Ex
                            (Ex
                              (And
                                (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil"))
                                (And
                                  (Equal (` "x") (# 1F))
                                  (And
                                    (Equal (` "y") (# 0F))
                                    (Atomic (SameType (+ 1)) (# 1F ∷ # 0F ∷ [])))))))
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (# 2F))
                                  (And
                                    (Equal (` "x") (# 1F))
                                    (And
                                      (Equal (` "y") (# 0F))
                                      (Atomic (SameMember (+ 1)) (# 2F ∷ # 1F ∷ # 0F ∷ []))))))))))))))))))
_ = refl

_ :
  unfold (SameMember -[1+ 2 ]) (` "t" ∷ ` "a" ∷ ` "b" ∷ [])
    ≡
      (Or
        (And
          (Equal (` "t") (atom "Nat"))
          (And
            (Equal (` "a") (atom "Z"))
            (Equal (` "b") (atom "Z"))))
        (Or
          (Ex
            (Ex
              (And
                (Equal (` "t") (atom "Nat"))
                (And
                  (Equal (` "a") (atom "S" ∙ # 1F))
                  (And
                    (Equal (` "b") (atom "S" ∙ # 0F))
                    (Atomic (SameMember -[1+ 2 ]) (atom "Nat" ∷ # 1F ∷ # 0F ∷ [])))))))
          (Or
            (Ex
              (And
                (Equal (` "t") (atom "Tree"))
                (And
                  (Equal (` "a") (# 0F))
                  (Equal (` "b") (# 0F)))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (` "t") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (` "a") (# 1F))
                          (And
                            (Equal (` "b") (# 0F))
                            (And
                              (Atomic (SameType -[1+ 2 ]) (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember -[1+ 2 ]) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 8F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 3F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                              (And
                                                (Ex
                                                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                                (Atomic (SameMember -[1+ 2 ]) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (` "t") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (` "a") (# 1F))
                            (And
                              (Equal (` "b") (# 0F))
                              (And
                                (Atomic (SameType -[1+ 2 ]) (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember -[1+ 2 ]) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameMember -[1+ 2 ]) (# 0F ∷ # 4F ∷ # 3F ∷ [])))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (` "t") (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "a") (# 4F ∙ # 3F))
                                    (And
                                      (Equal (` "b") (# 2F ∙ # 1F))
                                      (And
                                        (Atomic (SameType -[1+ 2 ]) (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember -[1+ 2 ]) (# 6F ∷ # 4F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameMember -[1+ 2 ]) (# 0F ∷ # 3F ∷ # 1F ∷ [])))))))))))))))
                  (Or
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (` "t") (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil"))
                                  (And
                                    (Equal (` "a") (# 3F))
                                    (And
                                      (Equal (` "b") (# 2F))
                                      (And
                                        (Atomic (SameType -[1+ 2 ]) (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember -[1+ 2 ]) (# 5F ∷ # 3F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (Atomic (SameMember -[1+ 2 ]) (# 1F ∷ # 0F ∷ # 0F ∷ []))))))))))))))
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (` "t") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                            (And
                              (Equal (` "a") (atom "Refl"))
                              (And
                                (Equal (` "b") (atom "Refl"))
                                (And
                                  (Atomic (SameType -[1+ 2 ]) (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ []))
                                  (Atomic (SameMember -[1+ 2 ]) (# 2F ∷ # 1F ∷ # 0F ∷ []))))))))))))))))
_ = refl

_ : eval 0 (atom "Nil") (atom "Quote" ∙ atom "A" ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 1 (atom "Nil") (atom "Quote" ∙ atom "A" ∙ atom "Nil") ≡ just (atom "A" , 0)
_ = refl

_ : eval 2 (atom "Nil") (atom "Pair" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 3 (atom "Nil") (atom "Pair" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "A" ∙ atom "B" , 0)
_ = refl

_ : eval 4 (atom "Nil") (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 5 (atom "Nil") (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "A" , 1)
_ = refl

_ : eval 10 (atom "Nil") (atom "Pair" ∙ (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 11 (atom "Nil") (atom "Pair" ∙ (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "A" ∙ atom "B" , 1)
_ = refl

_ : eval 3 (atom "A" ∙ atom "B" ∙ atom "Nil") (atom "Lam" ∙ (atom "Pair" ∙ (atom "Var" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 4 (atom "A" ∙ atom "B" ∙ atom "Nil") (atom "Lam" ∙ (atom "Pair" ∙ (atom "Var" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "Clo" ∙ (atom "B" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil" , 0)
_ = refl

_ : eval 10 (atom "Nil") (atom "App" ∙ (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Pair" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Var" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 11 (atom "Nil") (atom "App" ∙ (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Pair" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Var" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "A" , 2)
_ = refl

_ : eval 4 (atom "Nil") (atom "Let" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Pair" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 5 (atom "Nil") (atom "Let" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Pair" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "A" ∙ atom "A" , 0)
_ = refl

_ : eval 4 (atom "Nil") (atom "Split" ∙ (atom "Quote" ∙ (atom "A" ∙ atom "B") ∙ atom "Nil") ∙ (atom "Pair" ∙ (atom "Var" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "No" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 5 (atom "Nil") (atom "Split" ∙ (atom "Quote" ∙ (atom "A" ∙ atom "B") ∙ atom "Nil") ∙ (atom "Pair" ∙ (atom "Var" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "No" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "B" ∙ atom "A" , 0)
_ = refl

_ : eval 2 (atom "Nil") (atom "Split" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "No" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 3 (atom "Nil") (atom "Split" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "No" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "No" , 0)
_ = refl

_ : eval 16 (atom "Nil") (atom "Eq" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Same" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Different" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 17 (atom "Nil") (atom "Eq" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Same" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Different" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "Same" , 0)
_ = refl

_ : eval 12 (atom "Nil") (atom "Eq" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "App" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Same" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Different" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 13 (atom "Nil") (atom "Eq" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "App" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Same" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "Different" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "Different" , 0)
_ = refl

_ : eval 3 (atom "Nil") (atom "Split" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "No" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 4 (atom "Nil") (atom "Split" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "No" ∙ atom "Nil") ∙ atom "Nil") ≡ just (atom "Clo" , 0)
_ = refl

_ : eval 60 (atom "Nil") (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "App" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "App" ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 60 (atom "Nil") (atom "App" ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "B" ∙ atom "Nil") ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 60 (atom "Nil") (atom "Var" ∙ atom "Z" ∙ atom "Nil") ≡ nothing
_ = refl

_ : eval 60 (atom "Nil") (atom "A") ≡ nothing
_ = refl

_ :
  check
    (proof (Induct
      (Equal (# 0F) (# 0F))
      (proof (AllI
        (named "x")
        (proof (ImpI
          (All (All (Imp (Equal (` "x") (# 1F ∙ # 0F)) Bot)))
          (proof (Refl
            (` "x")))))))
      (proof (AllI
        (named "x")
        (proof (AllI
          (named "y")
          (proof (ImpI
            (Equal (` "x") (` "x"))
            (proof (ImpI
              (Equal (` "y") (` "y"))
              (proof (Refl
                (` "x" ∙ ` "y")))))))))))))
    ≡ just ([] ⊦
      (All
        (Equal (# 0F) (# 0F))))
_ = refl

_ :
  check
    (proof (AllI
      (named "z")
      (proof (ImpI
        (All (Equal (` "z") (# 0F)))
        (proof (Clash
          (proof (Subst
            (Equal (# 0F) (atom "B"))
            (proof (AllE
              (atom "A")
              (proof (Assume
                (All (Equal (` "z") (# 0F)))))))
            (proof (AllE
              (atom "B")
              (proof (Assume
                (All (Equal (` "z") (# 0F)))))))))))))))
    ≡ just ([] ⊦
      (All
        (Imp
          (All
            (Equal (# 1F) (# 0F)))
          Bot)))
_ = refl

_ :
  check
    (proof (ImpI
      (And (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))
      (proof (AndI
        (proof (AndE2
          (proof (Assume
            (And (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))))))
        (proof (AndE1
          (proof (Assume
            (And (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))))))))))
    ≡ just ([] ⊦
      (Imp
        (And
          (Equal (atom "A") (` "x"))
          (Equal (atom "B") (` "y")))
        (And
          (Equal (atom "B") (` "y"))
          (Equal (atom "A") (` "x")))))
_ = refl

_ :
  check
    (proof (ImpI
      (Or (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))
      (proof (OrE
        (proof (Assume
          (Or (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))))
        (proof (OrI2
          (Equal (atom "B") (` "y"))
          (proof (Assume
            (Equal (atom "A") (` "x"))))))
        (proof (OrI1
          (proof (Assume
            (Equal (atom "B") (` "y"))))
          (Equal (atom "A") (` "x"))))))))
    ≡ just ([] ⊦
      (Imp
        (Or
          (Equal (atom "A") (` "x"))
          (Equal (atom "B") (` "y")))
        (Or
          (Equal (atom "B") (` "y"))
          (Equal (atom "A") (` "x")))))
_ = refl

_ :
  check
    (proof (ImpI
      (Imp (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))
      (proof (ImpI
        (Equal (atom "A") (` "x"))
        (proof (ImpE
          (proof (Assume
            (Imp (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))))
          (proof (Assume
            (Equal (atom "A") (` "x"))))))))))
    ≡ just ([] ⊦
      (Imp
        (Imp
          (Equal (atom "A") (` "x"))
          (Equal (atom "B") (` "y")))
        (Imp
          (Equal (atom "A") (` "x"))
          (Equal (atom "B") (` "y")))))
_ = refl

_ :
  check
    (proof (ImpI
      (Ex (Equal (# 0F) (atom "A")))
      (proof (ExE
        (named "x")
        (proof (Assume
          (Ex (Equal (# 0F) (atom "A")))))
        (proof (ExI
          (Equal (# 0F) (atom "A"))
          (` "x")
          (proof (Assume
            (Equal (` "x") (atom "A"))))))))))
    ≡ just ([] ⊦
      (Imp
        (Ex
          (Equal (# 0F) (atom "A")))
        (Ex
          (Equal (# 0F) (atom "A")))))
_ = refl

_ :
  check
    (proof (ImpI
      Bot
      (proof (BotE
        (Equal (atom "A") (` "x"))
        (proof (Assume
          Bot))))))
    ≡ just ([] ⊦
      (Imp
        Bot
        (Equal (atom "A") (` "x"))))
_ = refl

_ :
  check
    (proof (ImpI
      (Equal (` "x" ∙ ` "y") (` "z" ∙ ` "w"))
      (proof (AndI
        (proof (PairInj1
          (proof (Assume
            (Equal (` "x" ∙ ` "y") (` "z" ∙ ` "w"))))))
        (proof (PairInj2
          (proof (Assume
            (Equal (` "x" ∙ ` "y") (` "z" ∙ ` "w"))))))))))
    ≡ just ([] ⊦
      (Imp
        (Equal (` "x" ∙ ` "y") (` "z" ∙ ` "w"))
        (And
          (Equal (` "x") (` "z"))
          (Equal (` "y") (` "w")))))
_ = refl

_ :
  check
    (proof (EqDec
      (` "x")
      (` "y")))
    ≡ just ([] ⊦
      (Or
        (Equal (` "x") (` "y"))
        (Imp
          (Equal (` "x") (` "y"))
          Bot)))
_ = refl

_ :
  check
    (proof (Fold
      (SameType (+ 0))
      (atom "Nat" ∷ atom "Nat" ∷ [])
      (proof (OrI1
        (proof (AndI
          (proof (Refl
            (atom "Nat")))
          (proof (Refl
            (atom "Nat")))))
        (Or (And (Equal (atom "Nat") (atom "Tree")) (Equal (atom "Nat") (atom "Tree"))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Ex (Ex (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 5F ∷ # 2F ∷ [])) (And (Or (Atomic (SameMember (+ 0)) (# 5F ∷ # 4F ∷ # 1F ∷ [])) (Equal (# 4F) (# 1F))) (Or (Atomic (SameMember (+ 0)) (# 5F ∷ # 3F ∷ # 0F ∷ [])) (Equal (# 3F) (# 0F))))))))))))))))))))))
    ≡ just ([] ⊦
      (Atomic (SameType (+ 0)) (atom "Nat" ∷ atom "Nat" ∷ [])))
_ = refl

_ :
  check
    (proof (Unfold
      (proof (Fold
        (SameType (+ 0))
        (atom "Nat" ∷ atom "Nat" ∷ [])
        (proof (OrI1
          (proof (AndI
            (proof (Refl
              (atom "Nat")))
            (proof (Refl
              (atom "Nat")))))
          (Or (And (Equal (atom "Nat") (atom "Tree")) (Equal (atom "Nat") (atom "Tree"))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Ex (Ex (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 5F ∷ # 2F ∷ [])) (And (Or (Atomic (SameMember (+ 0)) (# 5F ∷ # 4F ∷ # 1F ∷ [])) (Equal (# 4F) (# 1F))) (Or (Atomic (SameMember (+ 0)) (# 5F ∷ # 3F ∷ # 0F ∷ [])) (Equal (# 3F) (# 0F))))))))))))))))))))))))
    ≡ just ([] ⊦
      (Or
        (And
          (Equal (atom "Nat") (atom "Nat"))
          (Equal (atom "Nat") (atom "Nat")))
        (Or
          (And
            (Equal (atom "Nat") (atom "Tree"))
            (Equal (atom "Nat") (atom "Tree")))
          (Or
            (Ex
              (Ex
                (Ex
                  (Ex
                    (And
                      (Equal (atom "Nat") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                      (And
                        (Equal (atom "Nat") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                        (And
                          (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                          (All
                            (All
                              (Imp
                                (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                (Ex
                                  (Ex
                                    (And
                                      (Ex
                                        (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                        (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
            (Or
              (Ex
                (Ex
                  (Ex
                    (Ex
                      (And
                        (Equal (atom "Nat") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                        (And
                          (Equal (atom "Nat") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                          (And
                            (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                            (All
                              (All
                                (Imp
                                  (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                  (Ex
                                    (Ex
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
              (Or
                (Ex
                  (Ex
                    (Ex
                      (Ex
                        (And
                          (Equal (atom "Nat") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                          (And
                            (Equal (atom "Nat") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                            (And
                              (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
                (Or
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (And
                            (Equal (atom "Nat") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil"))
                            (And
                              (Equal (atom "Nat") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                              (And
                                (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                              (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ []))))))))))))))))
                  (Ex
                    (Ex
                      (Ex
                        (Ex
                          (Ex
                            (Ex
                              (And
                                (Equal (atom "Nat") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil"))
                                (And
                                  (Equal (atom "Nat") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil"))
                                  (And
                                    (Atomic (SameType (+ 0)) (# 5F ∷ # 2F ∷ []))
                                    (And
                                      (Or
                                        (Atomic (SameMember (+ 0)) (# 5F ∷ # 4F ∷ # 1F ∷ []))
                                        (Equal (# 4F) (# 1F)))
                                      (Or
                                        (Atomic (SameMember (+ 0)) (# 5F ∷ # 3F ∷ # 0F ∷ []))
                                        (Equal (# 3F) (# 0F))))))))))))))))))))
_ = refl

_ :
  check
    (proof (Cited
      "numbers"
      (proof (Fold
        (SameType (+ 0))
        (atom "Nat" ∷ atom "Nat" ∷ [])
        (proof (OrI1
          (proof (AndI
            (proof (Refl
              (atom "Nat")))
            (proof (Refl
              (atom "Nat")))))
          (Or (And (Equal (atom "Nat") (atom "Tree")) (Equal (atom "Nat") (atom "Tree"))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Pi" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Isect" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Sigma" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Sigma" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Or (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Set" ∙ # 3F ∙ # 2F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Set" ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 3F ∷ # 1F ∷ [])) (All (All (Imp (Atomic (SameMember (+ 0)) (# 5F ∷ # 1F ∷ # 0F ∷ [])) (Ex (Ex (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ []))) (And (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ []))) (Atomic (SameType (+ 0)) (# 1F ∷ # 0F ∷ [])))))))))))))))) (Ex (Ex (Ex (Ex (Ex (Ex (And (Equal (atom "Nat") (atom "Id" ∙ # 5F ∙ # 4F ∙ # 3F ∙ atom "Nil")) (And (Equal (atom "Nat") (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil")) (And (Atomic (SameType (+ 0)) (# 5F ∷ # 2F ∷ [])) (And (Or (Atomic (SameMember (+ 0)) (# 5F ∷ # 4F ∷ # 1F ∷ [])) (Equal (# 4F) (# 1F))) (Or (Atomic (SameMember (+ 0)) (# 5F ∷ # 3F ∷ # 0F ∷ [])) (Equal (# 3F) (# 0F))))))))))))))))))))))))
    ≡ just ([] ⊦
      (Atomic (SameType (+ 0)) (atom "Nat" ∷ atom "Nat" ∷ [])))
_ = refl

_ :
  check
    (proof (EvalRun
      5
      (atom "Nil")
      (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil")))
    ≡ just ([] ⊦
      (Atomic Evaluates (atom "S" ∙ atom "Z" ∷ atom "Nil" ∷ atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil" ∷ atom "A" ∷ [])))
_ = refl

_ :
  check
    (proof (Assume
      (Equal (atom "A") (` "x"))))
    ≡ just ((Equal (atom "A") (` "x")) ∷ [] ⊦
      (Equal (atom "A") (` "x")))
_ = refl

_ :
  check
    (proof (Assume
      (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))
    ≡ just ((All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))))) ∷ [] ⊦
      (All
        (Imp
          (Imp
            (Imp
              (Ex
                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))
              Bot)
            Bot)
          (Ex
            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))))))
_ = refl

_ :
  check
    (proof (ImpI
      (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))
      (proof (Assume
        (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))))
    ≡ just ([] ⊦
      (Imp
        (All
          (Imp
            (Imp
              (Imp
                (Ex
                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))
                Bot)
              Bot)
            (Ex
              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))
        (All
          (Imp
            (Imp
              (Imp
                (Ex
                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))
                Bot)
              Bot)
            (Ex
              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))
_ = refl

_ :
  check
    (proof (AllE
      (` "c")
      (proof (Cited
        "mp"
        (proof (Assume
          (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))))))
    ≡ just ((All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))))) ∷ [] ⊦
      (Imp
        (Imp
          (Imp
            (Ex
              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ ` "c" ∷ atom "Nil" ∷ [])))
            Bot)
          Bot)
        (Ex
          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ ` "c" ∷ atom "Nil" ∷ [])))))
_ = refl

_ :
  check
    (proof (ImpE
      (proof (AllE
        (atom "A")
        (proof (Assume
          (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))))
      (proof (Refl
        (atom "A")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (AllI
      (named "x")
      (proof (Assume
        (Equal (` "x") (` "x"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (ExE
      (named "x")
      (proof (Assume
        (Ex (Equal (# 0F) (atom "A")))))
      (proof (Assume
        (Equal (` "x") (atom "A"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (ExE
      (named "x")
      (proof (Assume
        (Equal (atom "A") (` "x"))))
      (proof (Assume
        (Equal (atom "A") (` "x"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (ExI
      (Equal (# 0F) (atom "A"))
      (` "x")
      (proof (Refl
        (` "y")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Fold
      (SameType (+ 0))
      (atom "Nat" ∷ [])
      (proof (Refl
        (atom "Nat")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Fold
      (SameType (+ 0))
      (atom "Nat" ∷ atom "Nat" ∷ [])
      (proof (Refl
        (atom "Nat")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Unfold
      (proof (Refl
        (` "x")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Unfold
      (proof (Assume
        (Atomic (SameType (+ 0)) (atom "Nat" ∷ []))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Clash
      (proof (Refl
        (atom "A")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Clash
      (proof (Assume
        (Equal (` "x" ∙ ` "y") (` "z" ∙ ` "w"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Clash
      (proof (Assume
        (Equal (atom "A") (` "x"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Subst
      (Equal (# 0F) (atom "B"))
      (proof (Refl
        (atom "A")))
      (proof (Refl
        (atom "C")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Subst
      (Equal (# 0F) (atom "B"))
      (proof (Assume
        (Equal (atom "A") (` "x"))))
      (proof (Assume
        (Equal (atom "A") (` "x"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (ImpE
      (proof (Assume
        (Imp (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))))
      (proof (Assume
        (Equal (atom "B") (` "y"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (ImpE
      (proof (Assume
        (Equal (atom "A") (` "x"))))
      (proof (Assume
        (Equal (atom "A") (` "x"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Induct
      (Equal (# 0F) (# 0F))
      (proof (AllI
        (named "x")
        (proof (AllI
          (named "y")
          (proof (ImpI
            (Equal (` "x") (` "x"))
            (proof (ImpI
              (Equal (` "y") (` "y"))
              (proof (Refl
                (` "x" ∙ ` "y")))))))))))
      (proof (AllI
        (named "x")
        (proof (AllI
          (named "y")
          (proof (ImpI
            (Equal (` "x") (` "x"))
            (proof (ImpI
              (Equal (` "y") (` "y"))
              (proof (Refl
                (` "x" ∙ ` "y")))))))))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (Induct
      (Equal (# 0F) (# 0F))
      (proof (AllI
        (named "x")
        (proof (ImpI
          (All (All (Imp (Equal (` "x") (# 1F ∙ # 0F)) Bot)))
          (proof (Refl
            (` "x")))))))
      (proof (AllI
        (named "x")
        (proof (ImpI
          (All (All (Imp (Equal (` "x") (# 1F ∙ # 0F)) Bot)))
          (proof (Refl
            (` "x")))))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (AndE1
      (proof (Refl
        (` "x")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (AndE2
      (proof (Refl
        (` "x")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (OrE
      (proof (Assume
        (Or (Equal (atom "A") (` "x")) (Equal (atom "B") (` "y")))))
      (proof (Assume
        (Equal (atom "A") (` "x"))))
      (proof (Assume
        (Equal (atom "B") (` "y"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (OrE
      (proof (Assume
        (Equal (atom "A") (` "x"))))
      (proof (Assume
        (Equal (atom "A") (` "x"))))
      (proof (Assume
        (Equal (atom "A") (` "x"))))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (BotE
      (Equal (atom "A") (` "x"))
      (proof (Refl
        (` "x")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (AllE
      (` "x")
      (proof (Refl
        (` "x")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (PairInj1
      (proof (Refl
        (atom "A")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (PairInj2
      (proof (Refl
        (atom "A")))))
    ≡ nothing
_ = refl

_ :
  check
    (proof (EvalRun
      4
      (atom "Nil")
      (atom "App" ∙ (atom "Lam" ∙ (atom "Quote" ∙ atom "Nil" ∙ atom "Nil") ∙ (atom "Var" ∙ atom "Z" ∙ atom "Nil") ∙ atom "Nil") ∙ (atom "Quote" ∙ atom "A" ∙ atom "Nil") ∙ atom "Nil")))
    ≡ nothing
_ = refl

_ : B.checkBundle withoutMP (B.bundle
    ((0 , (B.apply (Refl (atom "A")))) ∷ (1 , (B.apply (Refl (atom "B")))) ∷ [])
    (B.apply (AndI (B.cite 0) (B.cite 1))))
    ≡ just ([] ⊦
      (And
        (Equal (atom "A") (atom "A"))
        (Equal (atom "B") (atom "B"))))
_ = refl

_ : B.checkBundle withoutMP (B.bundle
    ((0 , (B.apply (Assume Bot))) ∷ (1 , (B.cite 0)) ∷ (0 , (B.cite 2)) ∷ [])
    (B.cite 1))
    ≡ just (Bot ∷ [] ⊦
      Bot)
_ = refl

_ : B.checkBundle withoutMP (B.bundle
    ((0 , (B.apply (Assume Bot))) ∷ (0 , (B.apply (AndE1 (B.cite 0)))) ∷ [])
    (B.cite 0))
    ≡ nothing
_ = refl

_ : B.checkBundle withoutMP (B.bundle
    ((1 , (B.cite 0)) ∷ (0 , (B.apply (Assume Bot))) ∷ [])
    (B.cite 1))
    ≡ nothing
_ = refl

_ : B.checkBundle withoutMP (B.bundle
    ((1 , (B.cite 0)) ∷ (0 , (B.apply (Assume Bot))) ∷ [])
    (B.apply (ImpI Bot (B.cite 0))))
    ≡ just ([] ⊦
      (Imp
        Bot
        Bot))
_ = refl

_ : B.checkBundle withoutMP (B.bundle
    ((0 , (B.apply (Assume (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))) ∷ [])
    (B.apply (ImpI (All (Imp (Imp (Imp (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))) Bot) Bot) (Ex (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ []))))) (B.cite 0))))
    ≡ just ([] ⊦
      (Imp
        (All
          (Imp
            (Imp
              (Imp
                (Ex
                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))
                Bot)
              Bot)
            (Ex
              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))
        (All
          (Imp
            (Imp
              (Imp
                (Ex
                  (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))
                Bot)
              Bot)
            (Ex
              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ # 1F ∷ atom "Nil" ∷ [])))))))
_ = refl

