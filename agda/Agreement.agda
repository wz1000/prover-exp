{-# OPTIONS --safe #-}

-- The definitions here, held to the kernel's.
--
-- This file is written by the kernel's tests (test/AgdaSpec.hs), which
-- fail if it is not what they would write. Each statement is of what
-- the kernel computes: a predicate unfolded at some arguments, or what
-- the evaluator returns with just enough steps and with one too few.
-- That the definitions here compute the same is what is checked.
module Agreement where

open import Data.Fin using (Fin)
open import Data.Fin.Patterns
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Definition
open import Evaluator
open import Names
open import Syntax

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
  unfold (SameType 0) (atom "Pi" ∙ ` "d" ∙ ` "f" ∙ atom "Nil" ∷ ` "t'" ∷ [])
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
                          (Atomic (SameType 0) (# 3F ∷ # 1F ∷ []))
                          (All
                            (All
                              (Imp
                                (Atomic (SameMember 0) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                (Ex
                                  (Ex
                                    (And
                                      (Ex
                                        (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                        (Atomic (SameType 0) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                            (Atomic (SameType 0) (# 3F ∷ # 1F ∷ []))
                            (All
                              (All
                                (Imp
                                  (Atomic (SameMember 0) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                  (Ex
                                    (Ex
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameType 0) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                              (Atomic (SameType 0) (# 3F ∷ # 1F ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember 0) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameType 0) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                                (Atomic (SameType 0) (# 3F ∷ # 1F ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember 0) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                              (Atomic (SameType 0) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                                    (Atomic (SameType 0) (# 5F ∷ # 2F ∷ []))
                                    (And
                                      (Or
                                        (Atomic (SameMember 0) (# 5F ∷ # 4F ∷ # 1F ∷ []))
                                        (Equal (# 4F) (# 1F)))
                                      (Or
                                        (Atomic (SameMember 0) (# 5F ∷ # 3F ∷ # 0F ∷ []))
                                        (Equal (# 3F) (# 0F)))))))))))))))))))
_ = refl

_ :
  unfold (SameType 2) (` "a" ∷ ` "b" ∷ [])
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
                          (Atomic (SameType 2) (# 3F ∷ # 1F ∷ []))
                          (All
                            (All
                              (Imp
                                (Atomic (SameMember 2) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                (Ex
                                  (Ex
                                    (And
                                      (Ex
                                        (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                        (Atomic (SameType 2) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                            (Atomic (SameType 2) (# 3F ∷ # 1F ∷ []))
                            (All
                              (All
                                (Imp
                                  (Atomic (SameMember 2) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                  (Ex
                                    (Ex
                                      (And
                                        (Ex
                                          (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameType 2) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                              (Atomic (SameType 2) (# 3F ∷ # 1F ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember 2) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                    (Ex
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameType 2) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                                (Atomic (SameType 2) (# 3F ∷ # 1F ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember 2) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (Ex
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 7F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (And
                                              (Ex
                                                (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                              (Atomic (SameType 2) (# 1F ∷ # 0F ∷ []))))))))))))))))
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
                                      (Atomic (SameType 2) (# 5F ∷ # 2F ∷ []))
                                      (And
                                        (Or
                                          (Atomic (SameMember 2) (# 5F ∷ # 4F ∷ # 1F ∷ []))
                                          (Equal (# 4F) (# 1F)))
                                        (Or
                                          (Atomic (SameMember 2) (# 5F ∷ # 3F ∷ # 0F ∷ []))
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
                                (Atomic (SameType 1) (# 1F ∷ # 0F ∷ [])))))))))))))))
_ = refl

_ :
  unfold (SameMember 0) (` "c" ∷ ` "a" ∙ ` "a'" ∷ ` "w" ∷ [])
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
                    (Atomic (SameMember 0) (atom "Nat" ∷ # 1F ∷ # 0F ∷ [])))))))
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
                              (Atomic (SameType 0) (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember 0) (# 5F ∷ # 1F ∷ # 0F ∷ []))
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
                                                (Atomic (SameMember 0) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))))))))))))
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
                                (Atomic (SameType 0) (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember 0) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameMember 0) (# 0F ∷ # 4F ∷ # 3F ∷ [])))))))))))))))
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
                                        (Atomic (SameType 0) (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember 0) (# 6F ∷ # 4F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameMember 0) (# 0F ∷ # 3F ∷ # 1F ∷ [])))))))))))))))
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
                                        (Atomic (SameType 0) (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember 0) (# 5F ∷ # 3F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (Atomic (SameMember 0) (# 1F ∷ # 0F ∷ # 0F ∷ []))))))))))))))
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
                                  (Atomic (SameType 0) (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ []))
                                  (Atomic (SameMember 0) (# 2F ∷ # 1F ∷ # 0F ∷ []))))))))))))))))
_ = refl

_ :
  unfold (SameMember 2) (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil" ∷ ` "x" ∷ ` "y" ∷ [])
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
                    (Atomic (SameMember 2) (atom "Nat" ∷ # 1F ∷ # 0F ∷ [])))))))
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
                              (Atomic (SameType 2) (atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Pi" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                              (All
                                (All
                                  (Imp
                                    (Atomic (SameMember 2) (# 5F ∷ # 1F ∷ # 0F ∷ []))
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
                                                (Atomic (SameMember 2) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))))))))))))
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
                                (Atomic (SameType 2) (atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ atom "Isect" ∙ # 3F ∙ # 2F ∙ atom "Nil" ∷ []))
                                (All
                                  (All
                                    (Imp
                                      (Atomic (SameMember 2) (# 5F ∷ # 1F ∷ # 0F ∷ []))
                                      (Ex
                                        (And
                                          (Ex
                                            (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 3F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                          (Atomic (SameMember 2) (# 0F ∷ # 4F ∷ # 3F ∷ [])))))))))))))))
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
                                        (Atomic (SameType 2) (atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ atom "Sigma" ∙ # 6F ∙ # 5F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember 2) (# 6F ∷ # 4F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 6F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ atom "Nil" ∷ # 1F ∷ [])))
                                            (Atomic (SameMember 2) (# 0F ∷ # 3F ∷ # 1F ∷ [])))))))))))))))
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
                                        (Atomic (SameType 2) (atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ atom "Set" ∙ # 5F ∙ # 4F ∙ atom "Nil" ∷ []))
                                        (And
                                          (Atomic (SameMember 2) (# 5F ∷ # 3F ∷ # 2F ∷ []))
                                          (And
                                            (Ex
                                              (Atomic Evaluates (# 0F ∷ atom "Nil" ∷ atom "App" ∙ (atom "Quote" ∙ # 5F ∙ atom "Nil") ∙ (atom "Quote" ∙ # 4F ∙ atom "Nil") ∙ atom "Nil" ∷ # 2F ∷ [])))
                                            (Atomic (SameMember 2) (# 1F ∷ # 0F ∷ # 0F ∷ []))))))))))))))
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
                                    (Atomic (SameType 2) (atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ atom "Id" ∙ # 2F ∙ # 1F ∙ # 0F ∙ atom "Nil" ∷ []))
                                    (Atomic (SameMember 2) (# 2F ∷ # 1F ∷ # 0F ∷ [])))))))))
                      (Or
                        (Ex
                          (Ex
                            (And
                              (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "U" ∙ atom "Z" ∙ atom "Nil"))
                              (And
                                (Equal (` "x") (# 1F))
                                (And
                                  (Equal (` "y") (# 0F))
                                  (Atomic (SameType 0) (# 1F ∷ # 0F ∷ [])))))))
                        (Or
                          (Ex
                            (Ex
                              (And
                                (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil"))
                                (And
                                  (Equal (` "x") (# 1F))
                                  (And
                                    (Equal (` "y") (# 0F))
                                    (Atomic (SameType 1) (# 1F ∷ # 0F ∷ [])))))))
                          (Ex
                            (Ex
                              (Ex
                                (And
                                  (Equal (atom "U" ∙ (atom "S" ∙ atom "Z") ∙ atom "Nil") (# 2F))
                                  (And
                                    (Equal (` "x") (# 1F))
                                    (And
                                      (Equal (` "y") (# 0F))
                                      (Atomic (SameMember 1) (# 2F ∷ # 1F ∷ # 0F ∷ []))))))))))))))))))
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

