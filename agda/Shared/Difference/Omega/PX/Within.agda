{-# OPTIONS --safe #-}

-- The classes of PX read as Transfer reads them for any machine, with
-- programs computing Type-2 names and K-complexity, are its classes read
-- with enumerations and the length of names, in the two-case form; the
-- converse inclusions hold on a space whose points each lie in a basic open.
module Shared.Difference.Omega.PX.Within where

open import Data.Nat using (ℕ; _+_)
open import Data.Nat.Properties using (+-comm)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; trans; cong)

open import Shared.Kernel.Syntax using (Tree; Nil; _∙_; numeral; CApp; CQuote)
import Shared.Difference.Omega.Programs as P
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Shared.Difference.Omega.Numbering using (module Numbering)
open import Shared.Difference.Omega.PX.Run using (Gives)
open import Shared.Difference.Omega.PX.Evaluator using (sound; evaluates)
open import Shared.Difference.Omega.PX.Codes using (Code; size)
open import Shared.Difference.Omega.PX.Numbering using (numbering; tests; module C)
open import Shared.Difference.Omega.PX.Complexity using
  (wrapᶜ; listᶜ; wrapped; listed-computes; short-bounded; bounded-short; wrapping; listing)
open import Shared.Difference.Omega.PX.Names using (on-wrapped; on-listed; through-wrapped; through-listed)
open import Shared.Difference.Omega.PX.Backward using (opens; opensAt; effective)
open import Data.Maybe using (just)
open import Shared.Difference.Omega.PX.Transfer using (px; module Notions; shiftᶜ; shifts)
open import Shared.Difference.Omega.Classes numbering using (Space; module Over; transport)
open import Shared.Difference.Omega.Effective numbering using (module Coded)

open Numbering numbering using (Bounded)

private
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

  _⟫_ : ∀ {A B D : Set} → A ↔ B → B ↔ D → A ↔ D
  (f , g) ⟫ (h , k) = (λ a → h (f a)) , (λ d → g (k d))

  flip : ∀ {A B : Set} → A ↔ B → B ↔ A
  flip (f , g) = g , f

  module Pn = Notions px

  tested : ∀ p f q → Pn.Tested p f q ↔ C.Test p f q
  tested p f q = flip (tests p f q)

  shifted : ∀ c u k E q → Pn.Hits (shiftᶜ c u) k E q ↔ Pn.Hits u (c + k) E q
  shifted c u k E q =
    (λ { (i , v , ran , ev) → i , v , proj₁ (shifts c (proj₁ u) k q i v) ran , ev }) ,
    (λ { (i , v , ran , ev) → i , v , proj₂ (shifts c (proj₁ u) k q i v) ran , ev })

  wide narrow : ℕ
  wide = 4 + size wrapping
  narrow = 4 + size listing

module _ (S : Space) where
  open Space S
  open Over S using (Classification; module Cases; InOpen)
  open Coded S effective using (Markov₂; Kᶜ₂)
  module PO = Pn.On S

  -- A point lies in an open of the family a code describes exactly when the
  -- code gives, on [k, q, i] for some i, a basis index of an open around it.
  inopen : ∀ u k x q → InOpen (opens u) k x q ↔ Pn.Hits u k (E x) q
  inopen u k x q = to , from
    where
      to : InOpen (opens u) k x q → Pn.Hits u k (E x) q
      to (z , v , eq , ev) = proj₁ (diagonal (P.nat z)) , v ,
        (numeral (proj₂ (diagonal (P.nat z))) , sound _ Nil _ eq) , ev

      from : Pn.Hits u k (E x) q → InOpen (opens u) k x q
      from (i , v , (_ , run′) , ev) with evaluates run′
      ... | d , value with reached i d
      ...   | s , at = P.num s , v , opened , ev
        where
          opened : opens u k q (P.num s) ≡ just v
          opened = subst (λ m → opensAt (proj₁ u) k q (diagonal m) ≡ just v) (sym (P.decode s))
            (subst (λ m → opensAt (proj₁ u) k q m ≡ just v) (sym at) value)

  markov-ν : ∀ A → Markov₂ A → PO.Markov A
  markov-ν A (p , ok) = on-wrapped p , λ x f computes →
    let same = λ q → flip (through-wrapped p f q) ⟫ flip (tested (on-wrapped p) f q)
    in transport (λ q → proj₁ (same q)) (λ q → proj₂ (same q)) (ok x (wrapᶜ f) (wrapped f (E x) computes))

  markov-η : (∀ x → ∃ λ y → E x y) → ∀ A → PO.Markov A → Markov₂ A
  markov-η covered A (p , ok) = on-listed p , λ x e names →
    let same = λ q → tested p (listᶜ e) q ⟫ flip (through-listed p e q)
    in transport (λ q → proj₁ (same q)) (λ q → proj₂ (same q))
      (ok x (listᶜ e) (listed-computes e (E x) (covered x) names))

  k-ν : ∀ A → Kᶜ₂ A → PO.Kolmogorov A
  k-ν A (u , ok) = shiftᶜ wide u , λ k x short →
    let same = λ q → inopen u (wide + k) x q ⟫ flip (shifted wide u k (E x) q)
    in transport (λ q → proj₁ (same q)) (λ q → proj₂ (same q))
      (ok (wide + k) x (subst (λ m → Bounded m (E x)) (+-comm k wide) (short-bounded k (E x) short)))

  k-η : (∀ x → ∃ λ y → E x y) → ∀ A → PO.Kolmogorov A → Kᶜ₂ A
  k-η covered A (w , ok) = shiftᶜ narrow w , λ k x named →
    let same = λ q → flip (shifted narrow w k (E x) q) ⟫ flip (inopen (shiftᶜ narrow w) k x q)
    in transport (λ q → proj₁ (same q)) (λ q → proj₂ (same q))
      (ok (narrow + k) x (subst (λ m → Pn.Short m (E x)) (+-comm k narrow)
        (bounded-short k (E x) (covered x) named)))
