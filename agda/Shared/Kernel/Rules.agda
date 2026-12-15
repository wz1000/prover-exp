{-# OPTIONS --safe #-}

-- The inference rules: Kernel.Thm.
--
-- `step` there takes a rule and the sequents of its premises to a
-- sequent, or refuses. Here a sequent is derivable by a rule when `step`
-- gives it: one way of deriving for each case in which it does. Citing a
-- proof by name changes nothing and is not a way of its own.
--
-- The hypotheses of a sequent are a set there and a list here, which may
-- repeat one or have them in another order.
module Shared.Kernel.Rules where

open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using () renaming (All to Every)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Definition as Definition
open import Shared.Kernel.Equality as Equality
open import Shared.Evaluation.Evaluator as Evaluator
open import Shared.Kernel.Names as Names
open import Shared.Kernel.Syntax as Syntax

Hyps : Set
Hyps = List (Fm 0)

delete : Fm 0 → Hyps → Hyps
delete p [] = []
delete p (h ∷ g) with h ≟ᶠ p
... | yes _ = delete p g
... | no _ = h ∷ delete p g

-- An atom equals neither a different atom nor a pair.
data Clashes : Tm 0 → Tm 0 → Set where
  atoms : ∀ {s t} → s ≢ t → Clashes (atom s) (atom t)
  atomPair : ∀ {s l r} → Clashes (atom s) (l ∙ r)
  pairAtom : ∀ {l r t} → Clashes (l ∙ r) (atom t)

-- What induction asks for pairs: the motive of a pair, given it of both
-- halves.
forPairs : Fm 1 → Fm 0
forPairs motive = All (All (Imp (of (# 1F)) (Imp (of (# 0F)) (of (# 1F ∙ # 0F)))))
  where
    # : _ → Tm 2
    # i = var (bound i)

    of : Tm 2 → Fm 2
    of t = instantiateWith t motive

-- The host kernel uses withoutMP. The extension is a subject of study.
data Logic : Set where
  withoutMP withMP : Logic

markovNil : Fm 0
markovNil = All (Imp (Imp (Imp success Bot) Bot) success)
  where
    success : Fm 1
    success = Ex (Eval (var (bound 0F)) Nil (var (bound 1F)) Nil)

private
  variable
    mode : Logic
    g d d₁ d₂ : Hyps
    p q r : Fm 0
    s t a b c e : Tm 0

infix 3 _⊢_ _⊢[_]_

data _⊢[_]_ : Hyps → Logic → Fm 0 → Set where
  assume : ∀ p → p ∷ [] ⊢[ mode ] p
  impI : ∀ p → g ⊢[ mode ] q → delete p g ⊢[ mode ] Imp p q
  impE : g ⊢[ mode ] Imp p q → d ⊢[ mode ] p → g ++ d ⊢[ mode ] q
  andI : g ⊢[ mode ] p → d ⊢[ mode ] q → g ++ d ⊢[ mode ] And p q
  andE1 : g ⊢[ mode ] And p q → g ⊢[ mode ] p
  andE2 : g ⊢[ mode ] And p q → g ⊢[ mode ] q
  orI1 : g ⊢[ mode ] p → ∀ q → g ⊢[ mode ] Or p q
  orI2 : ∀ p → g ⊢[ mode ] q → g ⊢[ mode ] Or p q
  orE : g ⊢[ mode ] Or p q → d₁ ⊢[ mode ] r → d₂ ⊢[ mode ] r → g ++ delete p d₁ ++ delete q d₂ ⊢[ mode ] r
  botE : ∀ p → g ⊢[ mode ] Bot → g ⊢[ mode ] p
  allI : ∀ x → Every (Fresh x) g → g ⊢[ mode ] p → g ⊢[ mode ] All (abstract′ x p)
  allE : ∀ t {q} → g ⊢[ mode ] All q → g ⊢[ mode ] instantiate t q
  exI : ∀ q t → g ⊢[ mode ] instantiate t q → g ⊢[ mode ] Ex q
  exE :
    ∀ x {q}
    → g ⊢[ mode ] Ex q
    → d ⊢[ mode ] r
    → Fresh x q
    → Fresh x r
    → Every (Fresh x) (delete (instantiate (var (free x)) q) d)
    → g ++ delete (instantiate (var (free x)) q) d ⊢[ mode ] r
  refl′ : ∀ t → [] ⊢[ mode ] Equal t t
  subst′ : ∀ motive → g ⊢[ mode ] Equal s t → d ⊢[ mode ] instantiate s motive → g ++ d ⊢[ mode ] instantiate t motive
  pairInj1 : g ⊢[ mode ] Equal (a ∙ b) (c ∙ e) → g ⊢[ mode ] Equal a c
  pairInj2 : g ⊢[ mode ] Equal (a ∙ b) (c ∙ e) → g ⊢[ mode ] Equal b e
  clash : g ⊢[ mode ] Equal s t → Clashes s t → g ⊢[ mode ] Bot
  eqDec : ∀ s t → [] ⊢[ mode ] Or (Equal s t) (Imp (Equal s t) Bot)
  induct : ∀ motive → g ⊢[ mode ] All (Imp notPair motive) → d ⊢[ mode ] forPairs motive → g ++ d ⊢[ mode ] All motive
  fold : ∀ predicate args → length args ≡ arity predicate → g ⊢[ mode ] unfold predicate args → g ⊢[ mode ] Atomic predicate args
  unfold′ : ∀ {predicate args} → g ⊢[ mode ] Atomic predicate args → length args ≡ arity predicate → g ⊢[ mode ] unfold predicate args
  evalRun :
    ∀ budget env code {v depth}
    → eval budget env code ≡ just (v , depth)
    → [] ⊢[ mode ] Eval (embed (numeral depth)) (embed env) (embed code) (embed v)
  markov : [] ⊢[ withMP ] markovNil

_⊢_ : Hyps → Fm 0 → Set
g ⊢ p = g ⊢[ withoutMP ] p
