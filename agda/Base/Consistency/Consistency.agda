{-# OPTIONS --safe #-}

-- The logic is sound for the model, and so consistent.
module Base.Consistency.Consistency where

open import Data.Empty using (⊥)
open import Data.List using ([]; length)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Shared.Kernel.Definition as Definition
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; eval-sound)
import Shared.Semantics.Model as Model
import Shared.Semantics.Types as Types
open import Shared.Kernel.Rules as Rules
import Shared.Kernel.Bundle as Bundle
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Syntax as Syntax
import Shared.Evaluation.Evaluates as Evaluates
import Base.Consistency.Soundness as Soundness
import Shared.Semantics.Typing as Typing

module WithSeed (S : Types.Seed) where
  open Model.WithSeed S
  open Typing.WithSeed S

  private
    module Sound = Soundness Evalᵣ Typeᴹ Memberᴹ

  open Sound
  open Sound public using (Valid; wherever)

  -- Each predicate is a fixed point of its clauses.
  unfolds :
    ∀ p args
    → length args ≡ arity p
    → ∀ (η : Env 0)
    → ⟦ unfold p args ⟧ η ↔ ⟦ Atomic p args ⟧ η
  unfolds Evaluates args len η = Evaluates.unfolds Typeᴹ Memberᴹ args len η
  unfolds (SameType l) args len η = unfolds-type l η args len
  unfolds (SameMember l) args len η = unfolds-member l η args len

  -- What is derived holds wherever its hypotheses do.
  sound : ∀ {g p} → g ⊢ p → Valid g p
  sound = soundness unfolds (λ budget env code eq → eval-sound budget env code eq)

  -- Nothing false is derived from no hypotheses.
  consistent : [] ⊢ Bot → ⊥
  consistent = consistency unfolds (λ budget env code eq → eval-sound budget env code eq)

  -- Nor is a type the same as one that is formed otherwise, say.
  distinct : ∀ {l} → [] ⊢ EqType l TNat TTree → ⊥
  distinct d with sound d .wherever (λ { (free x) → Nil }) []
  ... | ()

  -- The same of the checker: what a proof it accepts proves holds, and it
  -- accepts no proof of what is false.

  checked : ∀ π {g p} → check π ≡ just (g ⊦ p) → Valid g p
  checked π accepted = sound (check-derives π accepted)

  never-false : ∀ π → check π ≡ just ([] ⊦ Bot) → ⊥
  never-false π accepted = consistent (check-derives π accepted)

  bundle-consistent : ∀ d → Bundle.checkBundle withoutMP d ≡ just ([] ⊦ Bot) → ⊥
  bundle-consistent d ok = consistent (Bundle.derives withoutMP d ok)

open WithSeed Types.noSeed public
