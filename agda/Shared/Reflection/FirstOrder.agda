{-# OPTIONS --safe #-}

-- The logic of trees proves only what is true, with no model of the
-- predicates.
--
-- `Consistency` gets soundness of all the rules from a model of the
-- three predicates: evaluation as a relation, and the types by
-- induction and recursion together. The rules of the connectives, the
-- quantifiers, equality and induction ask nothing of the predicates,
-- so for the proofs that use only those a formula may be read with
-- every predicate holding of nothing: truth as Tarski defined it, by
-- recursion on the formula. It is the argument that the language makes
-- about its own checker in `theories/Base/Reflection/firstorder.px`.
module Shared.Reflection.FirstOrder where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (does)

open import Shared.Kernel.Equality as Equality
open import Base.Programs.Passed as Passed
open import Shared.Kernel.Rules as Rules using (delete; forPairs; withMP; markovNil)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Syntax as Syntax

-- No predicate holds of anything.
open import Shared.Semantics.Semantics (λ _ _ _ _ → ⊥) (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) public using (Env; ⟦_⟧)
open import Base.Consistency.Soundness (λ _ _ _ _ → ⊥) (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥)

-- Every rule but those of a predicate and of running a program.
allowed : Rule ⊤ → Bool
allowed (Fold _ _ _) = false
allowed (Unfold _) = false
allowed (EvalRun _ _ _) = false
allowed _ = true

-- What is proved is true wherever its hypotheses are.
Holds : Sequent → Set
Holds (g ⊦ p) = Valid g p

-- Each rule keeps it so.
step-holds : ∀ r {s} → allowed (forget r) ≡ true → Premises Holds r → step r ≡ just s → Holds s
step-holds (Assume p) _ _ refl = assume-valid p
step-holds (ImpI p (g ⊦ q)) _ h refl = impI-valid p h
step-holds (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) _ (h₁ , h₂) eq with then-just (does (p ≟ᶠ p′)) eq
... | agree , refl with is (p ≟ᶠ p′) agree
... | refl = impE-valid h₁ h₂
step-holds (AndI (g ⊦ p) (d ⊦ q)) _ (h₁ , h₂) refl = andI-valid h₁ h₂
step-holds (AndE1 (g ⊦ And p _)) _ h refl = andE1-valid h
step-holds (AndE2 (g ⊦ And _ q)) _ h refl = andE2-valid h
step-holds (OrI1 (g ⊦ p) q) _ h refl = orI1-valid q h
step-holds (OrI2 p (g ⊦ q)) _ h refl = orI2-valid p h
step-holds (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) _ (h₀ , h₁ , h₂) eq
  with then-just (does (r₁ ≟ᶠ r₂)) eq
... | agree , refl with is (r₁ ≟ᶠ r₂) agree
... | refl = orE-valid h₀ h₁ h₂
step-holds (BotE p (g ⊦ Bot)) _ h refl = botE-valid p h
step-holds (AllI x (g ⊦ p)) _ h eq with else-just (any (mentions x) g) eq
... | none , refl = allI-valid x (all-fresh x g none) h
step-holds (AllE t (g ⊦ All q)) _ h refl = allE-valid t h
step-holds (ExI q t (g ⊦ p)) _ h eq with then-just (does (p ≟ᶠ instantiate t q)) eq
... | agree , refl with is (p ≟ᶠ instantiate t q) agree
... | refl = exI-valid q t h
step-holds (ExE x (g ⊦ Ex q) (d ⊦ r)) _ (h₁ , h₂) eq
  with else-just (mentions x q ∨ mentions x r ∨ any (mentions x) (delete (instantiate (var (free x)) q) d)) eq
... | none , refl with both-false (mentions x q) none
... | noneᵠ , others with both-false (mentions x r) others
... | noneʳ , noneᵈ = exE-valid x h₁ h₂ (fresh x q noneᵠ) (fresh x r noneʳ) (all-fresh x _ noneᵈ)
step-holds (Refl t) _ _ refl = refl-valid t
step-holds (Subst motive (g ⊦ Equal s t) (d ⊦ p)) _ (h₁ , h₂) eq
  with then-just (does (p ≟ᶠ instantiate s motive)) eq
... | agree , refl with is (p ≟ᶠ instantiate s motive) agree
... | refl = subst-valid motive h₁ h₂
step-holds (PairInj1 (g ⊦ Equal (a ∙ _) (c ∙ _))) _ h refl = pairInj1-valid h
step-holds (PairInj2 (g ⊦ Equal (_ ∙ b) (_ ∙ e))) _ h refl = pairInj2-valid h
step-holds (Clash (g ⊦ Equal s t)) _ h eq with then-just (clashing s t) eq
... | differ , refl = clash-valid (clashes s t differ) h
step-holds (EqDec s t) _ _ refl = eqDec-valid s t
step-holds (Induct motive (g ⊦ atomCase) (d ⊦ pairCase)) _ (h₁ , h₂) eq
  with then-just (does (atomCase ≟ᶠ All (Imp notPair motive)) ∧ does (pairCase ≟ᶠ forPairs motive)) eq
... | agree , refl with both-true (does (atomCase ≟ᶠ All (Imp notPair motive))) agree
... | agreeᵃ , agreeᵖ
  with is (atomCase ≟ᶠ All (Imp notPair motive)) agreeᵃ | is (pairCase ≟ᶠ forPairs motive) agreeᵖ
... | refl | refl = induct-valid motive h₁ h₂
step-holds (Cited _ _) _ h refl = h

open Using allowed Holds step-holds public
  using ()
  renaming (uses to first-order; checked to first-order-holds)

-- So what a proof with those rules only proves from no hypotheses is
-- true, whatever its free variables are given; and none proves what is
-- false.

first-order-true : ∀ π {p} → first-order π ≡ true → check π ≡ just ([] ⊦ p) → ∀ η → ⟦ p ⟧ η
first-order-true π used accepted η = first-order-holds π used accepted .wherever η []

first-order-consistent : ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
first-order-consistent π used accepted = first-order-true π used accepted (λ { (free x) → Nil })

private
  markov-holds : Holds ([] ⊦ markovNil)
  markov-holds .wherever η [] c possible = ⊥-elim (possible λ { (_ , ()) })

module WithMarkov = UsingFor withMP allowed Holds step-holds (λ _ → markov-holds)

first-order-markov-true : ∀ π {p} → WithMarkov.uses π ≡ true →
  checkMarkov π ≡ just ([] ⊦ p) → ∀ η → ⟦ p ⟧ η
first-order-markov-true π used ok η = WithMarkov.checked π used ok .wherever η []

first-order-markov-consistent : ∀ π → WithMarkov.uses π ≡ true →
  checkMarkov π ≡ just ([] ⊦ Bot) → ⊥
first-order-markov-consistent π used ok = first-order-markov-true π used ok (λ _ → Nil)
