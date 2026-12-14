{-# OPTIONS --safe #-}

-- Index tests on the two kinds of names: programs computing a Type-2 name,
-- the paper's numbering ν, and enumerations, the numbering η of the
-- interface. A test on one kind is read on the other by applying it to the
-- wrapped or the listed name; that reading is a PX program. So the Markov
-- classes are the same on either kind, for points in some basic open.
module Shared.Difference.Omega.PX.Names where

open import Data.List using ([]; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax
open import Shared.Evaluation.Evaluation using (app; quote′)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator using (ev; sound; evaluates; closure; closure-sound)
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; case; none)
open import Shared.Difference.Omega.PX.Stages using (stager; unpairer)
open import Shared.Difference.Omega.PX.Codes
open import Shared.Difference.Omega.PX.Numbering using (numbering; tests; module C)
open import Shared.Difference.Omega.PX.Complexity
open import Shared.Difference.Omega.Classes numbering using (Space; module Over)

-- On [e, i], apply the test to [Clo (e ∷ Nil) g, i].
composing : Tree → Px
composing g =
  split (V "arg") "e" "rest"
    (split (V "rest") "i" "_"
      (V "p" ⋆ ((K (atom "Clo") ⊗ ((V "e" ⊗ K Nil) ⊗ (K g ⊗ K Nil))) ⊗ (V "i" ⊗ K Nil)))
      (K Nil))
    (K Nil)

compose : Tree → Tree → Tree
compose g p = Clo (p ∙ Nil) (compile ("arg" ∷ "p" ∷ []) (composing g))

composes : ∀ g p e i v → Gives p (Clo (e ∙ Nil) g ∙ numeral i ∙ Nil) v →
  Gives (compose g p) (e ∙ numeral i ∙ Nil) v
composes g p e i v given = gives $ step refl $ step refl $ callᵉ (computed refl) (computed refl) given

decomposes : ∀ g p e i v → Gives (compose g p) (e ∙ numeral i ∙ Nil) v →
  Gives p (Clo (e ∙ Nil) g ∙ numeral i ∙ Nil) v
decomposes g p e i v (_ , run′) with evaluates run′
... | d , value = inside d value
  where
    inside : ∀ d → ev d Nil (CApp (CQuote (compose g p)) (CQuote (e ∙ numeral i ∙ Nil))) ≡ just v →
      Gives p (Clo (e ∙ Nil) g ∙ numeral i ∙ Nil) v
    inside zero ()
    inside (suc zero) ()
    inside (suc (suc d)) value with closure p in opened | value
    ... | just (s , b) | ran with closure-sound p opened
    ...   | refl = Succ (numeral d) , app quote′ quote′ (sound d _ b ran)

opaque
  unfolding wrapping

  small-on-wrapped : ∀ {p} → Small p → Small (compose wrapping p)
  small-on-wrapped sp =
    _ , ((sp , _) , (toWitness {a? = small? (compile ("arg" ∷ "p" ∷ []) (composing wrapping))} _ , _))

opaque
  unfolding listing stager unpairer picker seeker interpreter case none

  small-on-listed : ∀ {p} → Small p → Small (compose listing p)
  small-on-listed sp =
    _ , ((sp , _) , (toWitness {a? = small? (compile ("arg" ∷ "p" ∷ []) (composing listing))} _ , _))

-- A test on enumerations, read on programs computing names, and conversely.
on-wrapped : Code → Code
on-wrapped (p , sp) = compose wrapping p , small-on-wrapped {p} sp

on-listed : Code → Code
on-listed (p , sp) = compose listing p , small-on-listed {p} sp

private
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

through-wrapped : ∀ p f q → C.Test (on-wrapped p) f q ↔ C.Test p (wrapᶜ f) q
through-wrapped p f q =
  (λ hit → let i , g = proj₁ (tests (on-wrapped p) f q) hit in
    proj₂ (tests p (wrapᶜ f) q) (i , decomposes wrapping (proj₁ p) (proj₁ f) i _ g)) ,
  (λ hit → let i , g = proj₁ (tests p (wrapᶜ f) q) hit in
    proj₂ (tests (on-wrapped p) f q) (i , composes wrapping (proj₁ p) (proj₁ f) i _ g))

through-listed : ∀ p e q → C.Test (on-listed p) e q ↔ C.Test p (listᶜ e) q
through-listed p e q =
  (λ hit → let i , g = proj₁ (tests (on-listed p) e q) hit in
    proj₂ (tests p (listᶜ e) q) (i , decomposes listing (proj₁ p) (proj₁ e) i _ g)) ,
  (λ hit → let i , g = proj₁ (tests p (listᶜ e) q) hit in
    proj₂ (tests (on-listed p) e q) (i , composes listing (proj₁ p) (proj₁ e) i _ g))

module Tests (S : Space) where
  open Space S
  open Over S

  -- ν⁻¹(A) = D_ω(I) ∩ dom ν, with I_q read from the code p.
  MarkovByν : Code → Classification → Set
  MarkovByν p A = ∀ x f → Computes (proj₁ f) (E x) → Literal (C.Test p f) (A x)

  Markovν : Classification → Set
  Markovν A = ∃ λ p → MarkovByν p A

  -- A Markov test on enumerations gives one on programs computing names.
  to-ν : ∀ A → Markov A → Markovν A
  to-ν A (p , ok) = on-wrapped p , λ x f computes →
    relabel (λ q → proj₂ (through-wrapped p f q)) (λ q → proj₁ (through-wrapped p f q))
      (ok x (wrapᶜ f) (wrapped f (E x) computes))

  -- And conversely, on a space whose points each lie in a basic open.
  from-ν : (∀ x → ∃ λ y → E x y) → ∀ A → Markovν A → Markov A
  from-ν covered A (p , ok) = on-listed p , λ x e names →
    relabel (λ q → proj₂ (through-listed p e q)) (λ q → proj₁ (through-listed p e q))
      (ok x (listᶜ e) (listed-computes e (E x) (covered x) names))
