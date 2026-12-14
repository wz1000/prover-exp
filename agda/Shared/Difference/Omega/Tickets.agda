{-# OPTIONS --safe #-}

open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Tickets (N : Numbering) where

open Numbering N hiding (_≟_)
open import Shared.Difference.Finite
open import Shared.Difference.Omega.Programs using (Tree; locate)
open import Shared.Difference.Omega.Traces N using (module Simulation)
open import Shared.Difference.Omega.Arrays
open import Shared.Difference.Omega.Tables using (module Table)
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin; toℕ)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.Nat using (ℕ; zero; suc; _<?_; _≟_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; subst; sym; trans)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)

module Check (p : Code) (n : ℕ) (candidate : Fin n → Code) where
  open Simulation p n candidate
  open Table n hiding (finite; number; canonical)
  open Power ⊥ (λ ()) (λ ()) using (low)
  open Stages
  open Ticket using (valid; Needs; result)

  make : Fin n → Values → (Cell → ℕ) → Ticket
  make a f ts = ticket a (inj₂ f) ts

  same? : ∀ (r : T.Rank) q → Dec (r ≡ inj₁ q)
  same? (inj₂ _) q = no λ ()
  same? (inj₁ r) q with number r ≟ number q
  ... | yes eq = yes (cong inj₁ (trans (sym (canonical r)) (trans (cong finite eq) (canonical q))))
  ... | no ne = no λ { refl → ne refl }

  less? : ∀ r q → Dec (T._≺_ r q)
  less? (inj₂ _) (inj₁ _) = no λ ()
  less? (inj₂ _) (inj₂ _) = no λ ()
  less? (inj₁ _) (inj₂ _) = yes tt
  less? (inj₁ (inj₂ ([] , r))) (inj₁ (inj₂ ([] , q))) with r <? q
  ... | yes lt = yes (low (λ ()) lt)
  ... | no ne = no λ { (low _ lt) → ne lt }

  drop? : ∀ w j k → Dec (Ticket.drop w j k)
  drop? w j zero = yes tt
  drop? w j (suc k) = less? (rank (Ticket.key w j) (suc k)) (rank (Ticket.key w j) k)

  valid? : ∀ a f ts → Dec (valid (make a f ts))
  valid? a f ts = all V.cells λ j →
    drop? (make a f ts) j (ts j) ×? same? (rank (a , j) (ts j)) (f j)

  prefix : Fin n → Cell → ℕ → List Obs
  prefix a j k = flatten (axis k) λ s → history (source (a , j) (toℕ s)) (toℕ s)

  required : Fin n → (Cell → ℕ) → List Obs
  required a ts = flatten V.cells λ j → prefix a j (ts j)

  from-list : ∀ a f ts E → Contains E (required a ts) → Needs (make a f ts) E
  from-list a f ts E seen j s i =
    unpack (axis (ts j)) {f = λ u → history (source (a , j) (toℕ u)) (toℕ u)}
      (unpack V.cells {f = λ l → prefix a l (ts l)} seen j) s _ (∈-lookup i)

  to-list : ∀ a f ts E → Needs (make a f ts) E → Contains E (required a ts)
  to-list a f ts E needs = pack V.cells {f = λ j → prefix a j (ts j)} λ j →
    pack (axis (ts j)) {f = λ s → history (source (a , j) (toℕ s)) (toℕ s)}
      λ s x mem → let i , eq = locate mem in subst E eq (needs j s i)

  module RoundTrip (a : Fin n) (f : Values) (ts : Cell → ℕ) where
    code = encodeTable f ts
    w = make a f ts
    w′ = make a (ranks code) (times code)

    preserves : valid w → valid w′
    preserves ok j = change j (times code j) (times-id f ts j) (ok j)
      where
        change : ∀ j t → t ≡ ts j → Ticket.drop w j (ts j) × rank (a , j) (ts j) ≡ inj₁ (f j) →
          Ticket.drop w′ j t × rank (a , j) t ≡ inj₁ (ranks code j)
        change j t eq (drop , hit) =
          pass t (subst (Ticket.drop w j) (sym eq) drop) ,
          trans (cong (rank (a , j)) eq) (trans hit (cong inj₁ (sym (ranks-id f ts j))))
          where
            pass : ∀ u → Ticket.drop w j u → Ticket.drop w′ j u
            pass zero x = x
            pass (suc _) x = x

    observations : ∀ E → Needs w E → Contains E (required a (times code))
    observations E needs = pack V.cells {f = λ j → prefix a j (times code j)} λ j →
      subst (λ t → Contains E (prefix a j t)) (sym (times-id f ts j))
        (unpack V.cells {f = λ l → prefix a l (ts l)} (to-list a f ts E needs) j)

    score : result w′ ≡ result w
    score = cong inj₂ (Compare.score (ranks code) f (ranks-id f ts))
