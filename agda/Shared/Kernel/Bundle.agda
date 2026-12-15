{-# OPTIONS --safe #-}

module Shared.Kernel.Bundle where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Rules using (Logic; withoutMP; withMP)
open import Shared.Kernel.Step
open Partial

data Body : Set where
  apply : Rule Body → Body
  cite : ℕ → Body
  mp : Body

Entries = List (ℕ × Body)

record Bundle : Set where
  constructor bundle
  field
    entries : Entries
    root : Body

Table : Set → Set
Table A = ℕ → Maybe A

extend : ∀ {A} → ℕ → Maybe A → Table A → Table A
extend i x t j with i ≟ j
... | yes _ = x
... | no _ = t j

-- Instantiate once with trees, once with sequents.
module Run {A : Set} (node : Rule A → Maybe A) (leaf : Maybe A) where
  mutual
    given : Table A → Body → Maybe A
    given t (cite i) = t i
    given t mp = leaf
    given t (apply r) = children t r >>= node

    children : Table A → Rule Body → Maybe (Rule A)
    children table (Assume p) = just (Assume p)
    children table (ImpI p a) = ImpI p <$> given table a
    children table (ImpE a b) = ImpE <$> given table a <*> given table b
    children table (AndI a b) = AndI <$> given table a <*> given table b
    children table (AndE1 a) = AndE1 <$> given table a
    children table (AndE2 a) = AndE2 <$> given table a
    children table (OrI1 a q) = (λ s → OrI1 s q) <$> given table a
    children table (OrI2 p a) = OrI2 p <$> given table a
    children table (OrE a b c) = OrE <$> given table a <*> given table b <*> given table c
    children table (BotE p a) = BotE p <$> given table a
    children table (AllI x a) = AllI x <$> given table a
    children table (AllE t a) = AllE t <$> given table a
    children table (ExI q t a) = ExI q t <$> given table a
    children table (ExE x a b) = ExE x <$> given table a <*> given table b
    children table (Refl t) = just (Refl t)
    children table (Subst motive a b) = Subst motive <$> given table a <*> given table b
    children table (PairInj1 a) = PairInj1 <$> given table a
    children table (PairInj2 a) = PairInj2 <$> given table a
    children table (Clash a) = Clash <$> given table a
    children table (EqDec s t) = just (EqDec s t)
    children table (Induct motive a b) = Induct motive <$> given table a <*> given table b
    children table (Fold predicate args a) = Fold predicate args <$> given table a
    children table (Unfold a) = Unfold <$> given table a
    children table (EvalRun budget env code) = just (EvalRun budget env code)
    children table (Cited name a) = Cited name <$> given table a

  all : Table A → Entries → Table A
  all t [] = t
  all t ((i , b) ∷ rest) = all (extend i (given t b) t) rest

  run : Bundle → Maybe A
  run (bundle es b) = given (all (λ _ → nothing) es) b

leaf : (m : Logic) → Maybe (ProofFor m)
leaf withoutMP = nothing
leaf withMP = just MarkovNil

module Trees (m : Logic) = Run (λ r → just (proof r)) (leaf m)
module Cached (m : Logic) = Run step (leaf m >>= replay)

module _ (m : Logic) where
  private
    module T = Trees m
    module C = Cached m

  expand : Bundle → Maybe (ProofFor m)
  expand = T.run

  checkBundle : Bundle → Maybe Sequent
  checkBundle = C.run

  private
    infix 3 _~_ _≈_
    data _~_ (p : Maybe (ProofFor m)) : Maybe Sequent → Set where
      matches : p ~ (p >>= replay)

    data _≈_ (p : Maybe (Rule (ProofFor m))) : Maybe (Rule Sequent) → Set where
      ready : p ≈ (p >>= inputs)

    equal : ∀ {p s} → p ~ s → (p >>= replay) ≡ s
    equal matches = refl

    one : (f : ∀ {A : Set} → A → Rule A)
        → (∀ (π : ProofFor m) → inputs (f π) ≡ (f <$> replay π))
        → ∀ {a s} → a ~ s → (f <$> a) ≈ (f <$> s)
    one f law {nothing} matches = ready
    one f law {just a} matches rewrite sym (law a) = ready

    two : (f : ∀ {A : Set} → A → A → Rule A)
        → (∀ (π ρ : ProofFor m) → inputs (f π ρ) ≡ (f <$> replay π <*> replay ρ))
        → ∀ {a b s t} → a ~ s → b ~ t → (f <$> a <*> b) ≈ (f <$> s <*> t)
    two f law {nothing} matches matches = ready
    two f law {just a} {nothing} matches matches with replay a
    ... | nothing = ready
    ... | just _ = ready
    two f law {just a} {just b} matches matches rewrite sym (law a b) = ready

    three : ∀ {a b c s t u} → a ~ s → b ~ t → c ~ u →
      (OrE <$> a <*> b <*> c) ≈ (OrE <$> s <*> t <*> u)
    three {nothing} matches matches matches = ready
    three {just a} {nothing} matches matches matches with replay a
    ... | nothing = ready
    ... | just _ = ready
    three {just a} {just b} {nothing} matches matches matches with replay a | replay b
    ... | nothing | _ = ready
    ... | just _ | nothing = ready
    ... | just _ | just _ = ready
    three {just a} {just b} {just c} matches matches matches = ready

    step-ok : ∀ r → (r >>= step) ≡ after r
    step-ok nothing = refl
    step-ok (just _) = refl

    apply-ok : ∀ {p s} → p ≈ s → (p >>= (λ r → just (proof r))) ~ (s >>= step)
    apply-ok {nothing} ready = matches
    apply-ok {just r} ready rewrite step-ok (inputs r) = matches

    record Agree (t : Table (ProofFor m)) (u : Table Sequent) : Set where
      constructor agree
      field at : ∀ i → t i ~ u i
    open Agree

    mutual
      body-ok : ∀ {t u} → Agree t u → ∀ b → T.given t b ~ C.given u b
      body-ok t (cite i) = at t i
      body-ok t mp = matches
      body-ok t (apply r) = apply-ok (children-ok t r)

      children-ok : ∀ {t u} → Agree t u → ∀ r → T.children t r ≈ C.children u r
      children-ok same (Assume p) = ready
      children-ok same (ImpI p a) = one (ImpI p) (λ _ → refl) (body-ok same a)
      children-ok same (ImpE a b) = two ImpE (λ _ _ → refl) (body-ok same a) (body-ok same b)
      children-ok same (AndI a b) = two AndI (λ _ _ → refl) (body-ok same a) (body-ok same b)
      children-ok same (AndE1 a) = one AndE1 (λ _ → refl) (body-ok same a)
      children-ok same (AndE2 a) = one AndE2 (λ _ → refl) (body-ok same a)
      children-ok same (OrI1 a q) = one (λ s → OrI1 s q) (λ _ → refl) (body-ok same a)
      children-ok same (OrI2 p a) = one (OrI2 p) (λ _ → refl) (body-ok same a)
      children-ok same (OrE a b c) = three (body-ok same a) (body-ok same b) (body-ok same c)
      children-ok same (BotE p a) = one (BotE p) (λ _ → refl) (body-ok same a)
      children-ok same (AllI x a) = one (AllI x) (λ _ → refl) (body-ok same a)
      children-ok same (AllE t a) = one (AllE t) (λ _ → refl) (body-ok same a)
      children-ok same (ExI q t a) = one (ExI q t) (λ _ → refl) (body-ok same a)
      children-ok same (ExE x a b) = two (ExE x) (λ _ _ → refl) (body-ok same a) (body-ok same b)
      children-ok same (Refl t) = ready
      children-ok same (Subst motive a b) = two (Subst motive) (λ _ _ → refl) (body-ok same a) (body-ok same b)
      children-ok same (PairInj1 a) = one PairInj1 (λ _ → refl) (body-ok same a)
      children-ok same (PairInj2 a) = one PairInj2 (λ _ → refl) (body-ok same a)
      children-ok same (Clash a) = one Clash (λ _ → refl) (body-ok same a)
      children-ok same (EqDec s t) = ready
      children-ok same (Induct motive a b) = two (Induct motive) (λ _ _ → refl) (body-ok same a) (body-ok same b)
      children-ok same (Fold predicate args a) = one (Fold predicate args) (λ _ → refl) (body-ok same a)
      children-ok same (Unfold a) = one Unfold (λ _ → refl) (body-ok same a)
      children-ok same (EvalRun budget env code) = ready
      children-ok same (Cited name a) = one (Cited name) (λ _ → refl) (body-ok same a)

    extend-ok : ∀ {t u} → Agree t u → ∀ i b →
      Agree (extend i (T.given t b) t) (extend i (C.given u b) u)
    at (extend-ok t i b) j with i ≟ j
    ... | yes _ = body-ok t b
    ... | no _ = at t j

    all-ok : ∀ {t u} → Agree t u → ∀ es → Agree (T.all t es) (C.all u es)
    all-ok t [] = t
    all-ok t ((i , b) ∷ rest) = all-ok (extend-ok t i b) rest

  exact : ∀ d → (expand d >>= replay) ≡ checkBundle d
  exact (bundle es b) = equal (body-ok (all-ok (agree (λ _ → matches)) es) b)

  accepted : ∀ d {s} → checkBundle d ≡ just s → ∃ λ (π : ProofFor m) → replay π ≡ just s
  accepted d ok with expand d | trans (exact d) ok
  ... | just π | eq = π , eq
  ... | nothing | ()

  derives : ∀ d {s} → checkBundle d ≡ just s → Derivable m s
  derives d ok with accepted d ok
  ... | π , eq = replay-derives π eq
