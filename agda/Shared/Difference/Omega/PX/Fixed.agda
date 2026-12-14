{-# OPTIONS --safe #-}

-- The recursion theorem for the switching procedure, for PX programs. At
-- the numeral n the program rebuilds its own code, finds the least rank the
-- test has reported for that code by stage n, and returns the history up to
-- stage n of the source that rank selects.
module Shared.Difference.Omega.PX.Fixed where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (∃; _×_; _,_)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal; select; reached)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator using (ev; sound; evaluates)
open import Shared.Difference.Omega.PX.Stages

-- In scope: the numeral, the builder, the test and the three sources.
switching : Px
switching =
  bind "e" (V "D" ⋆ V "D")
    (bind "b" (K ranker ⋆ (K ranker ⊗ (V "p" ⊗ (V "e" ⊗ V "n"))))
      (bind "c" (K selector ⋆ (V "b" ⊗ (V "a" ⊗ (V "i" ⊗ V "j"))))
        (K historian ⋆ (K historian ⊗ (V "c" ⊗ V "n")))))

parameters : Tree → Tree → Tree → Tree → Tree
parameters p a i j = p ∙ a ∙ i ∙ j ∙ Nil

opaque
  body : Tree
  body = compile ("n" ∷ "D" ∷ "p" ∷ "a" ∷ "i" ∷ "j" ∷ []) switching

  -- Applied to itself, the builder gives the program.
  maker : Tree
  maker = compile ("x" ∷ "p" ∷ "a" ∷ "i" ∷ "j" ∷ [])
    (K (atom "Clo") ⊗ ((V "x" ⊗ (V "p" ⊗ (V "a" ⊗ (V "i" ⊗ (V "j" ⊗ K Nil))))) ⊗ (K body ⊗ K Nil)))

  builder : Tree → Tree → Tree → Tree → Tree
  builder p a i j = Clo (parameters p a i j) maker

  fix : Tree → Tree → Tree → Tree → Tree
  fix p a i j = Clo (builder p a i j ∙ parameters p a i j) body

  fixes : ∀ p a i j n →
    Gives (fix p a i j) (numeral n) (history (select (Read.best p (fix p a i j) n) a i j) n)
  fixes p a i j n = gives $ letᵉ (computedAt 1 refl) $ letᵉ (invoke refl refl (ranks p _ n)) $
    letᵉ (invoke refl refl (selects _ a i j)) $ invoke refl refl (histories _ n)

module Switching (p a i j : Tree) where
  private
    e = fix p a i j
    chosen-at : ℕ → Tree
    chosen-at n = select (Read.best p e n) a i j

  within : ∀ n d x → x ∈ elements (batch (run d e (numeral n))) → Read.Switch p e a i j x
  within n d x seen with run d e (numeral n) in found | seen
  ... | just v | member rewrite unique (numeral d , sound d Nil _ found) (fixes p a i j n) =
    n , subst (x ∈_) (elements-history (chosen-at n) n) member

  to : ∀ x → Read.W e x → Read.Switch p e a i j x
  to x w with Read.appears e x w
  ... | s , seen with diagonal s | seen
  ...   | n , d | member = within n d x member

  from : ∀ x → Read.Switch p e a i j x → Read.W e x
  from x (n , mem) with fixes p a i j n
  ... | k , run′ with evaluates run′
  ...   | d , value with reached n d
  ...     | s , at = suc s , ∈-++⁺ˡ (subst (λ m → x ∈ elements (stageAt e m)) (sym at) inside)
    where
      inside : x ∈ elements (stageAt e (n , d))
      inside rewrite value = subst (x ∈_) (sym (elements-history (chosen-at n) n)) mem
