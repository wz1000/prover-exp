{-# OPTIONS --safe #-}

-- The Markov and K classes of M. Hoyrup and C. Rojas, arXiv:1409.6977,
-- Theorem 4, at level α of a presentation (Presentation), for the points of
-- an effective space. An index test is a code whose reports are read as codes
-- of ranks; a K description is a family of opens for every bound, indexed by
-- ranks. At the natural presentation of ω both are those of Omega.Classes.
open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Levels.Classes (N : Numbering) where

open Numbering N
open import Shared.Difference.Levels.Presentation using
  (Presentation; module Level; omega; Iff; D-ω)
open import Shared.Difference.Omega.Programs using (Tree)
open import Shared.Difference.Omega.Classes N as Ω using (Space)
import Shared.Difference.Omega.Levels as Λ
open import Data.Fin using (Fin)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)

module At (P : Presentation) where
  open Presentation P
  open Level P public

  -- The rank a reported number codes.
  reading : Maybe ℕ → Maybe Rank
  reading nothing = nothing
  reading (just q) = decode q

  -- e ∈ I_β for the family read from the test code p.
  Tests : Code → Code → Rank → Set
  Tests p e β = ∃ λ s → reading (report p e s) ≡ just β

  -- An index test given by any procedure of an index and a stage.
  Reports : (Code → Tree → Maybe Rank) → Code → Rank → Set
  Reports r e β = ∃ λ z → r e z ≡ just β

  -- U_{k,β} = ⋃ {B_v : U k β z ≡ just v}.
  Opens = ℕ → Rank → Tree → Maybe Obs

  module Over (S : Space) where
    open Space S

    InOpen : Opens → ℕ → X → Rank → Set
    InOpen U k x β = ∃ λ z → ∃ λ v → U k β z ≡ just v × E x v

    Classification = X → Fin 2

    -- In the two-case form of Correct.
    module Cases where
      MarkovBy : Code → Classification → Set
      MarkovBy p A = ∀ x e → Names e (E x) → Correct (Tests p e) (answer (A x))

      ProcedureBy : (Code → Tree → Maybe Rank) → Classification → Set
      ProcedureBy r A = ∀ x e → Names e (E x) → Correct (Reports r e) (answer (A x))

      KBy : Opens → Classification → Set
      KBy U A = ∀ k x → Bounded k (E x) → Correct (InOpen U k x) (answer (A x))

    -- ν⁻¹(A) = D_α(I) ∩ dom ν.
    MarkovBy : Code → Classification → Set
    MarkovBy p A = ∀ x e → Names e (E x) → Literal (Tests p e) (A x)

    ProcedureBy : (Code → Tree → Maybe Rank) → Classification → Set
    ProcedureBy r A = ∀ x e → Names e (E x) → Literal (Reports r e) (A x)

    -- A ∩ X_c(k) = D_α(U_k) ∩ X_c(k) for every k.
    KBy : Opens → Classification → Set
    KBy U A = ∀ k x → Bounded k (E x) → Literal (InOpen U k x) (A x)

    Markov Procedure K : Classification → Set
    Markov A = ∃ λ p → MarkovBy p A
    Procedure A = ∃ λ r → ProcedureBy r A
    K A = ∃ λ U → KBy U A

    -- The question of §6 at this presentation.
    Coincide : Set
    Coincide = ∀ A → Iff (Markov A) (K A)

module Natural = At omega

-- At the natural presentation of ω the classes are those of Omega.Classes.
module AtOmega (S : Space) where
  open Natural.Over S
  module O = Ω.Over S

  private
    reads : ∀ m → Natural.reading m ≡ m
    reads nothing = refl
    reads (just q) = refl

    tests : ∀ p e q → Iff (Natural.Tests p e q) (Test p e q)
    tests p e q =
      (λ { (s , eq) → s , trans (sym (reads (report p e s))) eq }) ,
      (λ { (s , eq) → s , trans (reads (report p e s)) eq })

    same : ∀ {H : ℕ → Set} {b} → Iff (Natural.Literal H b) (O.Literal H b)
    same {H} =
      (λ { (to , from) → (λ m → proj₁ (D-ω H) (to m)) , (λ inside → from (proj₂ (D-ω H) inside)) }) ,
      (λ { (to , from) → (λ m → proj₂ (D-ω H) (to m)) , (λ inside → from (proj₁ (D-ω H) inside)) })

  markov : ∀ p A → Iff (MarkovBy p A) (O.MarkovBy p A)
  markov p A =
    (λ ok x e name → O.relabel (λ q → proj₁ (tests p e q)) (λ q → proj₂ (tests p e q))
      (proj₁ same (ok x e name))) ,
    (λ ok x e name → proj₂ same (O.relabel (λ q → proj₂ (tests p e q)) (λ q → proj₁ (tests p e q))
      (ok x e name)))

  k : ∀ U A → Iff (KBy U A) (O.KBy U A)
  k U A = (λ ok k x bound → proj₁ same (ok k x bound)) , (λ ok k x bound → proj₂ same (ok k x bound))

  classes : ∀ A → Iff (Markov A) (O.Markov A) × Iff (K A) (O.K A)
  classes A =
    ((λ { (p , ok) → p , proj₁ (markov p A) ok }) , (λ { (p , ok) → p , proj₂ (markov p A) ok })) ,
    ((λ { (U , ok) → U , proj₁ (k U A) ok }) , (λ { (U , ok) → U , proj₂ (k U A) ok }))
