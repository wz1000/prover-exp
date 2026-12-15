{-# OPTIONS --safe #-}

open import Data.Bool using (Bool)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Maybe using (Maybe)
open import Shared.Kernel.Step as Step using (Rule; Sequent; Premises; forget; step)

-- Induction on what is accepted, as `Step.Using`, for proofs made with
-- some of the rules only, a rule being allowed by its form and by the
-- sequents it is applied to.
module Base.Levels.LevelUsing
  (allowed : Rule ⊤ → Bool)
  (admits : Rule Sequent → Bool)
  where

open import Data.Bool using (true; false; _∧_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl; trans; cong)
open import Shared.Kernel.Step
open import Shared.Kernel.Syntax using (Fm)

private
  both-true : ∀ x {y} → x ∧ y ≡ true → (x ≡ true) × (y ≡ true)
  both-true true e = refl , e

  seen : Maybe (Rule Sequent) → Bool
  seen (just r) = admits r
  seen nothing = true

mutual
  -- Whether a proof is made with those rules only.
  uses : Proof → Bool
  uses (markov-leaf ())
  uses (proof r) = allowed (forget r) ∧ seen (inputs r) ∧ within r

  within : Rule Proof → Bool
  within (Assume p) = true
  within (ImpI p a) = uses a
  within (ImpE a b) = uses a ∧ uses b
  within (AndI a b) = uses a ∧ uses b
  within (AndE1 a) = uses a
  within (AndE2 a) = uses a
  within (OrI1 a q) = uses a
  within (OrI2 p a) = uses a
  within (OrE a b c) = uses a ∧ uses b ∧ uses c
  within (BotE p a) = uses a
  within (AllI x a) = uses a
  within (AllE t a) = uses a
  within (ExI q t a) = uses a
  within (ExE x a b) = uses a ∧ uses b
  within (Refl t) = true
  within (Subst motive a b) = uses a ∧ uses b
  within (PairInj1 a) = uses a
  within (PairInj2 a) = uses a
  within (Clash a) = uses a
  within (EqDec s t) = true
  within (Induct motive a b) = uses a ∧ uses b
  within (Fold predicate args a) = uses a
  within (Unfold a) = uses a
  within (EvalRun budget env code) = true
  within (Cited name a) = uses a

module Checked
  (P : Sequent → Set)
  (step-keeps : ∀ r {s} → allowed (forget r) ≡ true → admits r ≡ true → Premises P r → step r ≡ just s → P s)
  where

 private
  Kept : Rule Proof → Rule Sequent → Set
  Kept r sequents = (forget sequents ≡ forget r) × Premises P sequents

 mutual
  checked : ∀ π {s} → uses π ≡ true → replay π ≡ just s → P s
  checked (markov-leaf ())
  checked (proof r) used eq with inputs r in found
  ... | just sequents with both-true (allowed (forget r)) used
  ... | isAllowed , rest with both-true (admits sequents) rest
  ... | isAdmitted , inside with kept r inside found
  ... | same , held = step-keeps sequents (trans (cong allowed same) isAllowed) isAdmitted held eq

  kept : ∀ r {sequents} → within r ≡ true → inputs r ≡ just sequents → Kept r sequents
  kept (Assume p) _ refl = refl , tt
  kept (ImpI p a) used eq with replay a in eqᵃ
  kept (ImpI p a) used refl | just _ = refl , checked a used eqᵃ
  kept (ImpE a b) used eq with replay a in eqᵃ | replay b in eqᵇ
  kept (ImpE a b) used refl | just _ | just _ with both-true (uses a) used
  ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
  kept (AndI a b) used eq with replay a in eqᵃ | replay b in eqᵇ
  kept (AndI a b) used refl | just _ | just _ with both-true (uses a) used
  ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
  kept (AndE1 a) used eq with replay a in eqᵃ
  kept (AndE1 a) used refl | just _ = refl , checked a used eqᵃ
  kept (AndE2 a) used eq with replay a in eqᵃ
  kept (AndE2 a) used refl | just _ = refl , checked a used eqᵃ
  kept (OrI1 a q) used eq with replay a in eqᵃ
  kept (OrI1 a q) used refl | just _ = refl , checked a used eqᵃ
  kept (OrI2 p a) used eq with replay a in eqᵃ
  kept (OrI2 p a) used refl | just _ = refl , checked a used eqᵃ
  kept (OrE a b c) used eq with replay a in eqᵃ | replay b in eqᵇ | replay c in eqᶜ
  kept (OrE a b c) used refl | just _ | just _ | just _ with both-true (uses a) used
  ... | usedᵃ , others with both-true (uses b) others
  ... | usedᵇ , usedᶜ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ , checked c usedᶜ eqᶜ
  kept (BotE p a) used eq with replay a in eqᵃ
  kept (BotE p a) used refl | just _ = refl , checked a used eqᵃ
  kept (AllI x a) used eq with replay a in eqᵃ
  kept (AllI x a) used refl | just _ = refl , checked a used eqᵃ
  kept (AllE t a) used eq with replay a in eqᵃ
  kept (AllE t a) used refl | just _ = refl , checked a used eqᵃ
  kept (ExI q t a) used eq with replay a in eqᵃ
  kept (ExI q t a) used refl | just _ = refl , checked a used eqᵃ
  kept (ExE x a b) used eq with replay a in eqᵃ | replay b in eqᵇ
  kept (ExE x a b) used refl | just _ | just _ with both-true (uses a) used
  ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
  kept (Refl t) _ refl = refl , tt
  kept (Subst motive a b) used eq with replay a in eqᵃ | replay b in eqᵇ
  kept (Subst motive a b) used refl | just _ | just _ with both-true (uses a) used
  ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
  kept (PairInj1 a) used eq with replay a in eqᵃ
  kept (PairInj1 a) used refl | just _ = refl , checked a used eqᵃ
  kept (PairInj2 a) used eq with replay a in eqᵃ
  kept (PairInj2 a) used refl | just _ = refl , checked a used eqᵃ
  kept (Clash a) used eq with replay a in eqᵃ
  kept (Clash a) used refl | just _ = refl , checked a used eqᵃ
  kept (EqDec s t) _ refl = refl , tt
  kept (Induct motive a b) used eq with replay a in eqᵃ | replay b in eqᵇ
  kept (Induct motive a b) used refl | just _ | just _ with both-true (uses a) used
  ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
  kept (Fold predicate args a) used eq with replay a in eqᵃ
  kept (Fold predicate args a) used refl | just _ = refl , checked a used eqᵃ
  kept (Unfold a) used eq with replay a in eqᵃ
  kept (Unfold a) used refl | just _ = refl , checked a used eqᵃ
  kept (EvalRun budget env code) _ refl = refl , tt
  kept (Cited name a) used eq with replay a in eqᵃ
  kept (Cited name a) used refl | just _ = refl , checked a used eqᵃ
