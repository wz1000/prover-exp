{-# OPTIONS --safe #-}

-- The setting of M. Hoyrup and C. Rojas, "On the information carried by
-- programs about the objects they compute", arXiv:1409.6977, §§2–3, with only
-- the operations used at level ω:
--   W_e[s], "the finite subset of [W_e] enumerated by stage s"   stage, history, W
--   the uniformly c.e. sets I_n of an index test, by stages       report, Test
--   K(x) ≤ k, by "a finite list of programs" (their Remark 2)     len, upto, listed, Bounded
--   the recursion theorem, as used for Theorem 4                  fix, fixed
-- Points are read as E_x = {u : x ∈ B_u}, and e names x when W_e = E_x (their
-- admissible numbering η). Codes and basis indices are abstract. A test reports
-- at most one rank per index and stage. The fixed point is asked only for the
-- switching procedure, and only with the same enumerated set.
module Shared.Difference.Omega.Numbering where

open import Shared.Difference.Omega.Programs using (better; select)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _≤′_; ≤′-step; ≤′-refl)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec)

-- A least witnessed rank has parity t, and no rank at all means t = 0.
Correct : (ℕ → Set) → Fin 2 → Set
Correct H t = (∀ r → H r → (∀ q → H q → q < r → ⊥) → r mod 2 ≡ t) ×
  ((∀ q → H q → ⊥) → Fin.zero ≡ t)

-- What the universal function gives by stages.
module Stages {Code Obs : Set} (stage : Code → ℕ → List Obs)
  (report : Code → Code → ℕ → Maybe ℕ) where

  Point = Obs → Set

  history : Code → ℕ → List Obs
  history e zero = []
  history e (suc s) = stage e s ++ history e s

  Out : Code → ℕ → Obs → Set
  Out e s x = x ∈ history e s

  W : Code → Obs → Set
  W e x = ∃ λ s → Out e s x

  grows : ∀ e {s t x} → s ≤ t → Out e s x → Out e t x
  grows e {s} {t} {x} le seen = go (≤⇒≤′ le)
    where
      go : ∀ {k} → s ≤′ k → Out e k x
      go ≤′-refl = seen
      go (≤′-step p) = ∈-++⁺ʳ _ (go p)

  appears : ∀ e x → W e x → ∃ λ s → x ∈ stage e s
  appears e x (s , seen) = go s seen
    where
      go : ∀ k → Out e k x → ∃ λ j → x ∈ stage e j
      go (suc k) found with ∈-++⁻ (stage e k) found
      ... | inj₁ now = k , now
      ... | inj₂ earlier = go k earlier

  Names : Code → Point → Set
  Names e E = (∀ x → W e x → E x) × (∀ x → E x → W e x)

  -- e ∈ I_q for the family read from the test code p.
  Test : Code → Code → ℕ → Set
  Test p e q = ∃ λ s → report p e s ≡ just q

  best : Code → Code → ℕ → Maybe ℕ
  best p e zero = nothing
  best p e (suc k) = better (best p e k) (report p e k)

  -- Copy a while no rank is seen at e, then i on even and j on odd least ranks.
  Switch : Code → Code → Code → Code → Code → Obs → Set
  Switch p e a i j x = ∃ λ s → x ∈ history (select (best p e s) a i j) s

record Numbering : Set₁ where
  field
    Code : Set
    Obs : Set
    _≟_ : (x y : Obs) → Dec (x ≡ y)
    stage : Code → ℕ → List Obs
    report : Code → Code → ℕ → Maybe ℕ
    len : Code → ℕ
    upto : ℕ → List Code
    listed : ∀ k e → len e ≤ k → e ∈ upto k

  open Stages stage report public

  Bounded : ℕ → Point → Set
  Bounded k E = ∃ λ e → len e ≤ k × Names e E

  -- The recursion theorem with parameters, for the one procedure used.
  field
    fix : Code → Code → Code → Code → Code
    fixed : ∀ p a i j x → let e = fix p a i j in
      (W e x → Switch p e a i j x) × (Switch p e a i j x → W e x)
