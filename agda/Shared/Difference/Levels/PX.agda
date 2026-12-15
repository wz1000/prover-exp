{-# OPTIONS --safe #-}

-- PX programs have the fixed point asked at ω·2. At the numeral n the
-- program rebuilds its own code, finds the least rank each of the two tests
-- has reported for that code by stage n, selects by the upper one and then by
-- the lower one, and returns the history up to stage n of the source chosen.
module Shared.Difference.Levels.PX where

open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal; select; reached; better)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator using (ev; sound; evaluates)
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; case; none)
open import Shared.Difference.Omega.PX.Codes using (Small; small?; Code)
open import Shared.Difference.Omega.PX.Stages
open import Shared.Difference.Omega.PX.Numbering as Numbering using (numbering; module C)
open import Shared.Difference.Levels.OmegaTwo using (slot)
open import Shared.Difference.Levels.Tracking numbering Shared.Difference.Levels.OmegaTwo.omega·2
  using (slotOf)
import Shared.Difference.Levels.TwoTests numbering as Two
open Two using (s₀; s₁; s₂; s₃; s₄; nest)

-- In scope: the numeral, the builder, the two tests and the five sources.
switching₂ : Px
switching₂ =
  bind "e" (V "D" ⋆ V "D")
    (bind "bl" (K ranker ⋆ (K ranker ⊗ (V "p" ⊗ (V "e" ⊗ V "n"))))
      (bind "bu" (K ranker ⋆ (K ranker ⊗ (V "q" ⊗ (V "e" ⊗ V "n"))))
        (bind "c" (K selector ⋆ (V "bu" ⊗ (V "a" ⊗ (V "i" ⊗ V "j"))))
          (bind "d" (K selector ⋆ (V "bl" ⊗ (V "c" ⊗ (V "k" ⊗ V "l"))))
            (K historian ⋆ (K historian ⊗ (V "d" ⊗ V "n")))))))

parameters₂ : Tree → Tree → Tree → Tree → Tree → Tree → Tree → Tree
parameters₂ p q a i j k l = p ∙ q ∙ a ∙ i ∙ j ∙ k ∙ l ∙ Nil

opaque
  body₂ : Tree
  body₂ = compile ("n" ∷ "D" ∷ "p" ∷ "q" ∷ "a" ∷ "i" ∷ "j" ∷ "k" ∷ "l" ∷ []) switching₂

  maker₂ : Tree
  maker₂ = compile ("x" ∷ "p" ∷ "q" ∷ "a" ∷ "i" ∷ "j" ∷ "k" ∷ "l" ∷ [])
    (K (atom "Clo") ⊗ ((V "x" ⊗ (V "p" ⊗ (V "q" ⊗ (V "a" ⊗ (V "i" ⊗ (V "j" ⊗ (V "k" ⊗
      (V "l" ⊗ K Nil)))))))) ⊗ (K body₂ ⊗ K Nil)))

  builder₂ : Tree → Tree → Tree → Tree → Tree → Tree → Tree → Tree
  builder₂ p q a i j k l = Clo (parameters₂ p q a i j k l) maker₂

  fix₂ : Tree → Tree → Tree → Tree → Tree → Tree → Tree → Tree
  fix₂ p q a i j k l = Clo (builder₂ p q a i j k l ∙ parameters₂ p q a i j k l) body₂

  fixes₂ : ∀ p q a i j k l n → let e = fix₂ p q a i j k l in
    Gives e (numeral n) (history (select (Read.best p e n) (select (Read.best q e n) a i j) k l) n)
  fixes₂ p q a i j k l n = gives $ letᵉ (computedAt 1 refl) $ letᵉ (invoke refl refl (ranks p _ n)) $
    letᵉ (invoke refl refl (ranks q _ n)) $ letᵉ (invoke refl refl (selects _ a i j)) $
    letᵉ (invoke refl refl (selects _ _ k l)) $ invoke refl refl (histories _ n)

module Switching₂ (p q a i j k l : Tree) where
  e = fix₂ p q a i j k l

  chosen-at : ℕ → Tree
  chosen-at n = select (Read.best p e n) (select (Read.best q e n) a i j) k l

  within : ∀ n d x → x ∈ elements (batch (run d e (numeral n))) → ∃ λ n → x ∈ Read.history (chosen-at n) n
  within n d x seen with run d e (numeral n) in found | seen
  ... | just v | member rewrite unique (numeral d , sound d Nil _ found) (fixes₂ p q a i j k l n) =
    n , subst (x ∈_) (elements-history (chosen-at n) n) member

  to : ∀ x → Read.W e x → ∃ λ n → x ∈ Read.history (chosen-at n) n
  to x w with Read.appears e x w
  ... | s , seen with diagonal s | seen
  ...   | n , d | member = within n d x member

  from : ∀ x → (∃ λ n → x ∈ Read.history (chosen-at n) n) → Read.W e x
  from x (n , mem) with fixes₂ p q a i j k l n
  ... | _ , run′ with evaluates run′
  ...   | d , value with reached n d
  ...     | s , at = suc s , ∈-++⁺ˡ (subst (λ m → x ∈ elements (stageAt e m)) (sym at) inside)
    where
      inside : x ∈ elements (stageAt e (n , d))
      inside rewrite value = subst (x ∈_) (sym (elements-history (chosen-at n) n)) mem

private
  -- Every atom of the program is in the stock.
  opaque
    unfolding fix₂ body₂ maker₂ builder₂ interpreter case none unpairer appender stager historian
      reader reporter comparer improver ranker evener selector

    smallness₂ : ∀ {p q a i j k l} → Small p → Small q → Small a → Small i → Small j → Small k →
      Small l → Small (fix₂ p q a i j k l)
    smallness₂ {p} {q} {a} {i} {j} {k} {l} sp sq sa si sj sk sl = _ ,
      ((_ , (ps , (toWitness {a? = small? maker₂} _ , _))) , ps) ,
      (toWitness {a? = small? body₂} _ , _)
      where
        ps : Small (parameters₂ p q a i j k l)
        ps = sp , sq , sa , si , sj , sk , sl , _

  bests : ∀ p e s → C.best p e s ≡ Read.best (proj₁ p) (proj₁ e) s
  bests p e zero = refl
  bests p e (suc s) = cong (λ b → better b (report (proj₁ p) (proj₁ e) s)) (bests p e s)

fix₂ᶜ : Code × Code → (Fin 5 → Code) → Code
fix₂ᶜ ((p , sp) , (q , sq)) τ =
  fix₂ p q (t s₀) (t s₃) (t s₄) (t s₁) (t s₂) ,
  smallness₂ sp sq (proj₂ (τ s₀)) (proj₂ (τ s₃)) (proj₂ (τ s₄)) (proj₂ (τ s₁)) (proj₂ (τ s₂))
  where t = λ k → proj₁ (τ k)

fixed₂ᶜ : ∀ pq τ x → let e = fix₂ᶜ pq τ in
  (C.W e x → Two.Switch₂ pq e τ x) × (Two.Switch₂ pq e τ x → C.W e x)
fixed₂ᶜ (p , q) τ x = to , from
  where
    e = fix₂ᶜ (p , q) τ
    t = λ k → proj₁ (τ k)
    open Switching₂ (proj₁ p) (proj₁ q) (t s₀) (t s₃) (t s₄) (t s₁) (t s₂)
      using (chosen-at) renaming (to to to′; from to from′)

    picked : ∀ n → Read.history (chosen-at n) n ≡ C.history (τ (slotOf slot (Two.track (p , q) e n))) n
    picked n = trans
      (cong (λ c → Read.history c n)
        (trans (cong₂ (λ b b′ → select b (select b′ (t s₀) (t s₃) (t s₄)) (t s₁) (t s₂))
          (sym (bests p e n)) (sym (bests q e n)))
          (nest t (C.best p e n) (C.best q e n))))
      (sym (Numbering.histories (τ (slotOf slot (Two.track (p , q) e n))) n))

    to : C.W e x → Two.Switch₂ (p , q) e τ x
    to (s , seen) with to′ x (s , subst (x ∈_) (Numbering.histories e s) seen)
    ... | n , mem = n , subst (x ∈_) (picked n) mem

    from : Two.Switch₂ (p , q) e τ x → C.W e x
    from (n , mem) with from′ x (n , subst (x ∈_) (sym (picked n)) mem)
    ... | s , seen = s , subst (x ∈_) (sym (Numbering.histories e s)) seen

twice : Two.Twice
twice = record { fix₂ = fix₂ᶜ ; fixed₂ = fixed₂ᶜ }

module Theorem = Two.Theorem twice

module Classes = Two.Classes twice
