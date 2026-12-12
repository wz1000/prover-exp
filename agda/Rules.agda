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
module Rules where

open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using () renaming (All to Every)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (yes; no)

open import Definition
open import Equality
open import Evaluator
open import Names
open import Syntax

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

private
  variable
    g d d₁ d₂ : Hyps
    p q r : Fm 0
    s t a b c e : Tm 0

infix 3 _⊢_

data _⊢_ : Hyps → Fm 0 → Set where
  assume : ∀ p → p ∷ [] ⊢ p
  impI : ∀ p → g ⊢ q → delete p g ⊢ Imp p q
  impE : g ⊢ Imp p q → d ⊢ p → g ++ d ⊢ q
  andI : g ⊢ p → d ⊢ q → g ++ d ⊢ And p q
  andE1 : g ⊢ And p q → g ⊢ p
  andE2 : g ⊢ And p q → g ⊢ q
  orI1 : g ⊢ p → ∀ q → g ⊢ Or p q
  orI2 : ∀ p → g ⊢ q → g ⊢ Or p q
  orE : g ⊢ Or p q → d₁ ⊢ r → d₂ ⊢ r → g ++ delete p d₁ ++ delete q d₂ ⊢ r
  botE : ∀ p → g ⊢ Bot → g ⊢ p
  allI : ∀ x → Every (Fresh x) g → g ⊢ p → g ⊢ All (abstract′ x p)
  allE : ∀ t {q} → g ⊢ All q → g ⊢ instantiate t q
  exI : ∀ q t → g ⊢ instantiate t q → g ⊢ Ex q
  exE :
    ∀ x {q}
    → g ⊢ Ex q
    → d ⊢ r
    → Fresh x q
    → Fresh x r
    → Every (Fresh x) (delete (instantiate (var (free x)) q) d)
    → g ++ delete (instantiate (var (free x)) q) d ⊢ r
  refl′ : ∀ t → [] ⊢ Equal t t
  subst′ : ∀ motive → g ⊢ Equal s t → d ⊢ instantiate s motive → g ++ d ⊢ instantiate t motive
  pairInj1 : g ⊢ Equal (a ∙ b) (c ∙ e) → g ⊢ Equal a c
  pairInj2 : g ⊢ Equal (a ∙ b) (c ∙ e) → g ⊢ Equal b e
  clash : g ⊢ Equal s t → Clashes s t → g ⊢ Bot
  eqDec : ∀ s t → [] ⊢ Or (Equal s t) (Imp (Equal s t) Bot)
  induct : ∀ motive → g ⊢ All (Imp notPair motive) → d ⊢ forPairs motive → g ++ d ⊢ All motive
  fold : ∀ predicate args → length args ≡ arity predicate → g ⊢ unfold predicate args → g ⊢ Atomic predicate args
  unfold′ : ∀ {predicate args} → g ⊢ Atomic predicate args → length args ≡ arity predicate → g ⊢ unfold predicate args
  evalRun :
    ∀ budget env code {v depth}
    → eval budget env code ≡ just (v , depth)
    → [] ⊢ Eval (embed (numeral depth)) (embed env) (embed code) (embed v)
