{-# OPTIONS --safe #-}

-- PX values over the finite stock of atoms, under the evaluation relation,
-- satisfy the interface: names enumerate by stages, tests report by
-- stages, codes are measured by their pairs, and the switching procedure
-- has a fixed point that is itself a PX program.
module Shared.Difference.Omega.PX.Numbering where

import Data.Fin as Fin
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax using (Tree; Nil; _∙_; numeral)
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Difference.Omega.Numbering using (Numbering; module Stages)
open import Shared.Difference.Omega.Programs using (better; select; diagonal; reached)
open import Shared.Difference.Omega.PX.Run using (Gives)
open import Shared.Difference.Omega.PX.Evaluator using (sound; evaluates)
open import Shared.Difference.Omega.PX.Codes
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; case; none)
open import Shared.Difference.Omega.PX.Stages using (stage; report; module Read; unpairer; appender;
  stager; historian; reader; reporter; comparer; improver; ranker; evener; selector;
  run; elements; batch; stageAt; reportAt; answer; number-sound; number-numeral)
open import Shared.Difference.Omega.PX.Fixed using (fix; body; maker; builder; module Switching)

stageᶜ : Code → ℕ → List Tree
stageᶜ e s = stage (proj₁ e) s

reportᶜ : Code → Code → ℕ → Maybe ℕ
reportᶜ p e s = report (proj₁ p) (proj₁ e) s

module C = Stages stageᶜ reportᶜ

histories : ∀ e s → C.history e s ≡ Read.history (proj₁ e) s
histories e zero = refl
histories e (suc s) = cong (stage (proj₁ e) s ++_) (histories e s)

private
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

private
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

-- What the stages mean: a name enumerates the members of the lists it
-- returns for numerals, and a test reports the numerals it returns for [e, i].
enumerates : ∀ e x → C.W e x ↔ ∃ λ i → ∃ λ xs → Gives (proj₁ e) (numeral i) xs × x ∈ elements xs
enumerates e x = to , from
  where
    within : ∀ i d → x ∈ elements (batch (run d (proj₁ e) (numeral i))) →
      ∃ λ i → ∃ λ xs → Gives (proj₁ e) (numeral i) xs × x ∈ elements xs
    within i d seen with run d (proj₁ e) (numeral i) in found | seen
    ... | just xs | member = i , xs , (numeral d , sound d Nil _ found) , member

    to : C.W e x → ∃ λ i → ∃ λ xs → Gives (proj₁ e) (numeral i) xs × x ∈ elements xs
    to w with C.appears e x w
    ... | s , seen with diagonal s | seen
    ...   | i , d | member = within i d member

    from : (∃ λ i → ∃ λ xs → Gives (proj₁ e) (numeral i) xs × x ∈ elements xs) → C.W e x
    from (i , xs , (_ , run′) , member) with evaluates run′
    ... | d , value with reached i d
    ...   | s , at = suc s , ∈-++⁺ˡ (subst (λ m → x ∈ elements (stageAt (proj₁ e) m)) (sym at) inside)
      where
        inside : x ∈ elements (stageAt (proj₁ e) (i , d))
        inside rewrite value = member

tests : ∀ p e q → C.Test p e q ↔ ∃ λ i → Gives (proj₁ p) (proj₁ e ∙ numeral i ∙ Nil) (numeral q)
tests p e q = to , from
  where
    within : ∀ i d → answer (run d (proj₁ p) (proj₁ e ∙ numeral i ∙ Nil)) ≡ just q →
      ∃ λ i → Gives (proj₁ p) (proj₁ e ∙ numeral i ∙ Nil) (numeral q)
    within i d eq with run d (proj₁ p) (proj₁ e ∙ numeral i ∙ Nil) in found | eq
    ... | just v | read with number-sound v read
    ...   | refl = i , numeral d , sound d Nil _ found

    to : C.Test p e q → ∃ λ i → Gives (proj₁ p) (proj₁ e ∙ numeral i ∙ Nil) (numeral q)
    to (s , hit) = within (proj₁ (diagonal s)) (proj₂ (diagonal s)) hit

    from : (∃ λ i → Gives (proj₁ p) (proj₁ e ∙ numeral i ∙ Nil) (numeral q)) → C.Test p e q
    from (i , _ , run′) with evaluates run′
    ... | d , value with reached i d
    ...   | s , at = s , trans (cong (reportAt (proj₁ p) (proj₁ e)) at)
      (trans (cong answer value) (number-numeral q))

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
