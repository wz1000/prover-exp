{-# OPTIONS --safe #-}

-- Tree programs that receive their own code satisfy the interface.
module Shared.Difference.Omega.Trees where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Nat using (suc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (subst; sym)

fixed : ∀ p a i j x → let e = copy p a i j in
  (W e x → Switch p e a i j x) × (Switch p e a i j x → W e x)
fixed p a i j x = to , from
  where
    e = copy p a i j

    to : W e x → Switch p e a i j x
    to w with appears e x w
    ... | s , seen = s , subst (x ∈_) (switch p a i j s) seen

    from : Switch p e a i j x → W e x
    from (s , seen) = suc s , ∈-++⁺ˡ (subst (x ∈_) (sym (switch p a i j s)) seen)

numbering : Numbering
numbering = record
  { Code = Tree
  ; Obs = Tree
  ; _≟_ = _≟_
  ; stage = batch
  ; report = report
  ; len = size
  ; upto = short
  ; listed = listed
  ; fix = copy
  ; fixed = fixed
  }
