{-# OPTIONS --safe #-}

module Markov.Accessibility.Termination where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Countermodels using (Independent; module Constant)
open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Accessibility.Walk
open import Shared.Agreement.Accessibility using (graphInduction; terminationInduction; linearTermination)
open import Shared.Kernel.Rules using (_⊢_; impI)
open import Shared.Kernel.Step using (checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (noSeed; _·_⇓_; ⇓-deterministic)
open import Markov.Accessibility.Independence using (Proves; interpret)
open import Markov.Accessibility.Induction using (module Interpretation)
import Markov.Interpretation.Cover as C
import Markov.Interpretation.Semantics as M
import Markov.Interpretation.Types as T
open import Markov.Kernel.Discharge using (extend)

formation : Tree → Tree → Fm 0
formation s x = EqType (+ 0) (embed (Graph.node s x)) (embed (Graph.node s x))

module Standard (R : Set) where
  open C R hiding (stop)
  open M noSeed R
  open Interpretation R using (module AtGraph)

  decode : ∀ s x η → ⟦ formation s x ⟧ η → Typeᴹ (+ 0) (Graph.node s x) (Graph.node s x)
  decode s x η p rewrite embed-sem (Graph.node s x) η = p

  walk-formed : ∀ s x → Typeᴹ (+ 0) (Graph.node s x) (Graph.node s x) → J (Stops (walk s) x)
  walk-formed s x formed = go progress refl formed
    where
      open AtGraph s (Stops (walk s))

      progress : ∀ y → J (Answers y → J (Below y → J (Stops (walk s) y)))
      progress y = pure λ total → pure λ down → total Nil >>= λ where
        (atom a , p) → pure (stop p)
        (z ∙ t , p) → down z >>= λ rec → mapJ (continue p) (rec (Nil , t , p))

  valid : ∀ η → ⟦ linearTermination ⟧ η
  valid η s = pure λ x → pure λ _ → pure (walk-formed s x)

walk-from-proof : ∀ s x → Proves (Imp graphInduction (formation s x)) → Stops (walk s) x
walk-from-proof s x d =
  let R = Stops (walk s) x
      η = λ _ → Nil
  in C.run R (Interpretation.sound R d η) λ p →
       C.run R (Standard.walk-formed R s x (Standard.decode R s x η p)) (λ v → v)

checked-walk : ∀ π s x →
  checkMarkov π ≡ just ([] ⊦ Imp graphInduction (formation s x)) → Stops (walk s) x
checked-walk π s x ok = walk-from-proof s x (replay-derives π ok)

markov-walk : ∀ s x → Proves (formation s x) → Stops (walk s) x
markov-walk s x d = walk-from-proof s x (impI graphInduction d)

base-walk : ∀ s x → [] ⊢ formation s x → Stops (walk s) x
base-walk s x d = markov-walk s x (extend d)

private
  open C ⊥
  module Seeded where
    S = Constant.choice ⊥
    open M S ⊥
    open T.OfLevel S ⊥ 0

    refute-termination : ∀ η → ¬ ⟦ terminationInduction ⟧ η
    refute-termination η rule =
      run (rule Self.step) λ atS → run (atS (walk Self.step)) λ atP →
      run (atP λ x → pure λ _ → pure λ down →
        down x >>= λ rec → rec (Nil , Nil , Self.run x Nil)) λ step →
      run (step Nil) λ atX → run (atX (seed tt)) diverges

    refute-linear : ∀ η → ¬ ⟦ linearTermination ⟧ η
    refute-linear η rule = run (rule Self.step) λ atS → run (atS Nil) λ atX →
      let total = λ x → pure λ v → pure λ _ → pure λ i → pure (x ∙ i , Self.run x i)
          cover = λ x → pure λ y → pure λ e → pure (atNil {x} {y} e)
       in run (atX (total , cover)) λ finish → run (finish (seed tt)) diverges
      where
        open Graph Self.step
        atNil : ∀ {x y} → Edge y x → ∃ λ t → Self.step · (x ∙ Nil) ⇓ (y ∙ t)
        atNil {x} (i , t , p) with ⇓-deterministic (Self.run x i) p
        ... | refl = Nil , Self.run x Nil

  separate : ∀ {p} → (∀ η → ¬ M.⟦_⟧ Seeded.S ⊥ p η) → (∀ η → M.⟦_⟧ noSeed ⊥ p η) →
    Independent Proves p
  separate bad good =
    (λ d → run (interpret Seeded.S d) (bad (λ _ → Nil))) ,
    (λ d → run (interpret noSeed d) λ no → run (no (good (λ _ → Nil))) ⊥-elim)

termination : Independent Proves terminationInduction
termination = separate Seeded.refute-termination (Interpretation.termination-valid ⊥)

linear : Independent Proves linearTermination
linear = separate Seeded.refute-linear (Standard.valid ⊥)

in-base : ∀ {p} → Independent Proves p → Independent ([] ⊢_) p
in-base ind = (λ d → proj₁ ind (extend d)) , (λ d → proj₂ ind (extend d))
