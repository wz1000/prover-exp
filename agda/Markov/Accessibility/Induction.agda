{-# OPTIONS --safe #-}

module Markov.Accessibility.Induction where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Accessibility.Countermodels using (Independent; module Constant)
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Accessibility.Walk using (Stops)
open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Agreement.Accessibility using (graphInduction; terminationInduction)
open import Shared.Kernel.Rules using (_⊢_; _⊢[_]_; impE; assume; markovNil; withMP)
open import Shared.Kernel.Step using (checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (noSeed; At; ⇓-deterministic; _·_⇓_; isect)
import Shared.Semantics.Model as Model
import Markov.Interpretation.Cover as C
import Markov.Interpretation.Semantics as M
import Markov.Interpretation.Types as T
open import Markov.Accessibility.Independence using (Proves; interpret; module EmptyFamily)
open import Markov.Interpretation.Consistency using (with-markov)
open import Markov.Kernel.Discharge using (discharge; extend)
open import Markov.Kernel.Principle using (nil-result)
open import Markov.Kernel.Results using (Goal; result; bot; extract)

module Interpretation (R : Set) where
  open C R
  open M noSeed R
  open T.OfLevel noSeed R 0
  open At

  module AtGraph (s : Tree) (Holds : Tree → Set) where
    open Graph s

    Answers : Tree → Set
    Answers y = ∀ i → J (∃ λ v → s · (y ∙ i) ⇓ v)

    Below : Tree → Set
    Below y = ∀ z → J (Edge z y → J (Holds z))

    module _ (progress : ∀ y → J (Answers y → J (Below y → J (Holds y)))) where
      go : ∀ {A B y} → A ≡ node y → Ty A B → J (Holds y)
      go {y = y} refl (binder isect tree h) =
        progress y >>= λ advance → advance (λ i → mapJ (λ t → ran (onˡ t)) (h i i refl)) >>= λ apply →
          apply λ z → pure λ where
            (i , t , p) →
              let d = h i i refl in choose (plan d) >>= λ j →
                let u = out d j in go (⇓-deterministic (onˡ u) (branch p)) (ty u)

  valid : ∀ η → ⟦ graphInduction ⟧ η
  valid η s = pure λ x → pure λ formed → pure λ f → pure λ _ → pure λ progress →
    AtGraph.go s (λ y → ∃ λ t → (f · y ⇓ t) × Memberᴹ (+ 1) t TRefl TRefl) progress refl formed

  termination-valid : ∀ η → ⟦ terminationInduction ⟧ η
  termination-valid η s = pure λ p → pure λ progress → pure λ x → pure λ formed →
    AtGraph.go s (Stops p) progress refl formed

  sound : ∀ {p} → [] ⊢[ withMP ] Imp graphInduction p → ∀ η → J (⟦ p ⟧ η)
  sound d η = with-markov noSeed R nil-result (impE (discharge d) (assume markovNil)) η []
    >>= λ apply → apply (valid η)

checked : ∀ π {p} → Goal p → checkMarkov π ≡ just ([] ⊦ Imp graphInduction p) → ∀ η → Model.⟦ p ⟧ η
checked π shape ok η = extract shape η λ R → Interpretation.sound R (replay-derives π ok) η

consistent : ∀ π → checkMarkov π ≡ just ([] ⊦ Imp graphInduction Bot) → ⊥
consistent π ok = checked π (result bot) ok (λ _ → Nil)

private
  open C ⊥
  open EmptyFamily 1
  module L = T.OfLevel (Constant.choice ⊥) ⊥ 0

  reject : Proves graphInduction → ⊥
  reject d = run (interpret (Constant.choice ⊥) d) λ rule →
    run (rule Self.step) λ atS → run (atS Nil) λ atX → run (atX (L.seed tt)) λ acc →
    run (acc emptyFamily) λ family → run (family propositions) λ induction →
    run (induction λ x → pure λ _ → pure λ down →
      down x >>= λ atSelf → atSelf (Nil , Nil , Self.run x Nil)) reject-at

independent : Independent Proves graphInduction
independent = reject , λ d →
  run (interpret noSeed d) λ refute → run (refute (Interpretation.valid ⊥ (λ _ → Nil))) ⊥-elim

base : Independent ([] ⊢_) graphInduction
base = (λ d → proj₁ independent (extend d)) , (λ d → proj₂ independent (extend d))
