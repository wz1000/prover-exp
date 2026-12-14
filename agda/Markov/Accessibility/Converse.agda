{-# OPTIONS --safe #-}

module Markov.Accessibility.Converse where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum using (inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Countermodels using (module Constant; Independent)
open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Agreement.Accessibility using (converse)
open import Shared.Evaluation.Evaluation
open import Shared.Kernel.Rules using (_⊢_)
open import Shared.Kernel.Step using (checkMarkov; check; replay-derives; check-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (Seed; noSeed; At; ⇓-deterministic; _·_⇓_; isect)
open import Markov.Accessibility.Independence using (interpret; Proves)
open import Markov.Interpretation.Cover ⊥
import Markov.Interpretation.Semantics as M
import Markov.Interpretation.Types as T
open import Markov.Kernel.Discharge using (extend)

private
  Child : Tree → Tree → Tree → Set
  Child r y x = ∃ λ k → Evalᵣ k Nil (CApp (CApp (CQuote r) (CQuote y)) (CQuote x)) (atom "True")

  module Standard where
    open M noSeed ⊥
    open T.OfLevel noSeed ⊥ 0
    open At

    module AtGraph (s r f : Tree) where
      open Graph s

      Holds : Tree → Set
      Holds y = ∃ λ t → (f · y ⇓ t) × Memberᴹ (+ 0) t TRefl TRefl

      module _ (covers : ∀ z → J (∀ y → J (Child r z y → J (Edge z y))))
               (progress : ∀ y → J ((∀ z → J (Child r z y → J (Holds z))) → J (Holds y))) where
        go : ∀ {C D y} → C ≡ node y → Ty C D → J (Holds y)
        go {y = y} refl (binder isect tree h) =
          progress y >>= λ advance → advance λ z → pure λ e →
            covers z >>= λ atZ → atZ y >>= λ atZY → atZY e >>= λ where
              (i , t , p) →
                let d = h i i refl in choose (plan d) >>= λ j →
                  let u = out d j in go (⇓-deterministic (onˡ u) (branch p)) (ty u)

    valid : ∀ η → ⟦ converse ⟧ η
    valid η s = pure λ r → pure λ x → pure λ where
      (_ , covers) → pure λ formed → pure λ f → pure λ _ → pure λ progress →
        AtGraph.go s r f covers progress refl formed

  module Seeded where
    S : Seed
    S = Constant.choice ⊥
    open M S ⊥
    open T.OfLevel S ⊥ 0
    open Graph Self.step

    same : Tree
    same = Clo Nil (CLam (CPair (CVar Zero) (CQuote Nil))
      (CEq (CVar (numeral 1)) (CVar Zero) (CQuote (atom "True")) (CQuote (atom "False"))))

    self : ∀ x → Child same x x
    self x = numeral 2 , app (app quote′ quote′ (lam (pair var-here quote′))) quote′
      (eq-same (var-there var-here) var-here quote′)

    sound : ∀ {x y} → Edge y x → Child same y x
    sound {x} (i , t , p) with ⇓-deterministic (Self.run x i) p
    ... | refl = self x

    covers : ∀ {x y} → Child same y x → Edge y x
    covers (_ , app (app quote′ quote′ (lam (pair var-here quote′))) quote′
      (eq-same (var-there var-here) var-here quote′)) = Nil , Nil , Self.run _ Nil

    impossible : Tree
    impossible = TId TTree Nil Zero

    emptyFamily : Tree
    emptyFamily = Clo Nil (CQuote impossible)

    constant : ∀ x → emptyFamily · x ⇓ impossible
    constant x = numeral 1 , app quote′ quote′ quote′

    empty : ∀ {u v} → Memberᴹ (+ 0) impossible u v → ⊥
    empty (ident tree _ _ , _ , _ , ())

    reject : ∀ η → ¬ ⟦ converse ⟧ η
    reject η h =
      run (h Self.step) λ atS → run (atS same) λ atR → run (atR Nil) λ atX →
      let total = λ x → pure λ i → pure (x ∙ i , Self.run x i)
          forward = λ y → pure λ x → pure λ e → pure (sound {x} {y} e)
          reverse = λ y → pure λ x → pure λ e → pure (covers {x} {y} e)
       in run (atX ((total , forward) , reverse)) λ atGraph →
      run (atGraph (seed tt)) λ acc → run (acc emptyFamily) λ family →
      run (family λ x → pure (impossible , constant x , ident tree (inj₂ refl) (inj₂ refl) ,
        λ u → pure λ v → pure λ e → ⊥-elim (empty e))) λ induction →
      run (induction λ x → pure λ down → down x >>= λ atSelf → atSelf (self x)) λ where
        (_ , call , e) → empty-at call e
      where
        empty-at : ∀ {t} → emptyFamily · Nil ⇓ t → Memberᴹ (+ 0) t TRefl TRefl → ⊥
        empty-at call e with ⇓-deterministic (constant Nil) call
        ... | refl = empty e

independent : Independent Proves converse
independent =
  (λ d → run (interpret Seeded.S d) (Seeded.reject (λ _ → Nil))) ,
  (λ d → run (interpret noSeed d) λ refute → run (refute (Standard.valid (λ _ → Nil))) ⊥-elim)

base : Independent ([] ⊢_) converse
base = (λ d → proj₁ independent (extend d)) , (λ d → proj₂ independent (extend d))

no-certificate : ∀ π → Independent (λ p → checkMarkov π ≡ just ([] ⊦ p)) converse
no-certificate π =
  (λ ok → proj₁ independent (replay-derives π ok)) ,
  (λ ok → proj₂ independent (replay-derives π ok))

no-base-certificate : ∀ π → Independent (λ p → check π ≡ just ([] ⊦ p)) converse
no-base-certificate π =
  (λ ok → proj₁ base (check-derives π ok)) ,
  (λ ok → proj₂ base (check-derives π ok))
