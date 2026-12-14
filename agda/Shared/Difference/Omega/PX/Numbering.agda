{-# OPTIONS --safe #-}

-- PX values over the finite stock of atoms, under the evaluation relation,
-- satisfy the interface: names enumerate by stages, tests report by
-- stages, codes are measured by their pairs, and the switching procedure
-- has a fixed point that is itself a PX program.
module Shared.Difference.Omega.PX.Numbering where

import Data.Fin as Fin
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax using (Tree)
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Difference.Omega.Numbering using (Numbering; module Stages)
open import Shared.Difference.Omega.Programs using (better; select)
open import Shared.Difference.Omega.PX.Codes
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; case; none)
open import Shared.Difference.Omega.PX.Stages using (stage; report; module Read; unpairer; appender;
  stager; historian; reader; reporter; comparer; improver; ranker; evener; selector)
open import Shared.Difference.Omega.PX.Fixed using (fix; body; maker; builder; module Switching)

stageᶜ : Code → ℕ → List Tree
stageᶜ e s = stage (proj₁ e) s

reportᶜ : Code → Code → ℕ → Maybe ℕ
reportᶜ p e s = report (proj₁ p) (proj₁ e) s

module C = Stages stageᶜ reportᶜ

private
  histories : ∀ e s → C.history e s ≡ Read.history (proj₁ e) s
  histories e zero = refl
  histories e (suc s) = cong (stage (proj₁ e) s ++_) (histories e s)

  bests : ∀ p e s → C.best p e s ≡ Read.best (proj₁ p) (proj₁ e) s
  bests p e zero = refl
  bests p e (suc s) = cong (λ b → better b (report (proj₁ p) (proj₁ e) s)) (bests p e s)

  selects : ∀ m (a i j : Code) → proj₁ (select m a i j) ≡ select m (proj₁ a) (proj₁ i) (proj₁ j)
  selects nothing a i j = refl
  selects (just r) a i j with r mod 2
  ... | Fin.zero = refl
  ... | Fin.suc _ = refl

  -- Every atom of the programs is in the stock.
  opaque
    unfolding fix body maker builder interpreter case none unpairer appender stager historian
      reader reporter comparer improver ranker evener selector

    smallness : ∀ {p a i j} → Small p → Small a → Small i → Small j → Small (fix p a i j)
    smallness sp sa si sj = _ ,
      ((_ , ((sp , sa , si , sj , _) , (toWitness {a? = small? maker} _ , _))) , (sp , sa , si , sj , _)) ,
      (toWitness {a? = small? body} _ , _)

fixᶜ : Code → Code → Code → Code → Code
fixᶜ p a i j = fix (proj₁ p) (proj₁ a) (proj₁ i) (proj₁ j) , smallness (proj₂ p) (proj₂ a) (proj₂ i) (proj₂ j)

fixedᶜ : ∀ p a i j x → let e = fixᶜ p a i j in
  (C.W e x → C.Switch p e a i j x) × (C.Switch p e a i j x → C.W e x)
fixedᶜ p a i j x = to , from
  where
    e = fixᶜ p a i j
    open Switching (proj₁ p) (proj₁ a) (proj₁ i) (proj₁ j)
      renaming (to to to′; from to from′)

    chosen : ∀ s → Read.history (select (Read.best (proj₁ p) (proj₁ e) s) (proj₁ a) (proj₁ i) (proj₁ j)) s ≡
      C.history (select (C.best p e s) a i j) s
    chosen s = trans (cong (λ c → Read.history c s)
      (trans (cong (λ b → select b (proj₁ a) (proj₁ i) (proj₁ j)) (sym (bests p e s)))
        (sym (selects (C.best p e s) a i j))))
      (sym (histories (select (C.best p e s) a i j) s))

    to : C.W e x → C.Switch p e a i j x
    to (s , seen) with to′ x (s , subst (x ∈_) (histories e s) seen)
    ... | n , mem = n , subst (x ∈_) (chosen n) mem

    from : C.Switch p e a i j x → C.W e x
    from (n , mem) with from′ x (n , subst (x ∈_) (sym (chosen n)) mem)
    ... | s , seen = s , subst (x ∈_) (sym (histories e s)) seen

numbering : Numbering
numbering = record
  { Code = Code
  ; Obs = Tree
  ; _≟_ = _≟ᵗʳᵉᵉ_
  ; stage = stageᶜ
  ; report = reportᶜ
  ; len = len
  ; upto = upto
  ; listed = listed
  ; fix = fixᶜ
  ; fixed = fixedᶜ
  }
