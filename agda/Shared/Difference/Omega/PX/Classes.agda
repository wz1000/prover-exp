{-# OPTIONS --safe #-}

-- The classes at level ω for PX programs. On any effective space the Markov
-- class is contained in the K class, and every K class whose family is a PX
-- program is a Markov class, its test a PX program that a PX program
-- computes from the family's code. On a space whose finite intersections of
-- basic opens a PX program computes, the Markov classes are exactly the K
-- classes whose family is a PX program, each code computed from the other by
-- a PX program. The equality transfers along size-bounded translations.
module Shared.Difference.Omega.PX.Classes where

open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Shared.Kernel.Syntax using (Nil)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Omega.Numbering using (module Numbering)
open import Shared.Difference.Omega.PX.Codes using (Code)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.PX.Run using (Gives)
open import Shared.Difference.Omega.PX.Backward using (effective; opens; backwardᶜ; backer; backing)
open import Shared.Difference.Omega.PX.Forward using (forwardᶜ; forwarder; forwarding)
open import Shared.Difference.Omega.PX.Coverage using (Meets; covers)
open import Shared.Difference.Omega.PX.Within using (inopen; markov-ν; markov-η; k-ν; k-η)
open import Shared.Difference.Omega.PX.Transfer using (Machine; Acceptable; BoundedTranslation; additive; module WithBounds)
open import Shared.Difference.Omega.Classes numbering using (Space; module Over; transport)
open import Shared.Difference.Omega.Effective numbering using (module Coded)
open import Shared.Difference.Omega.Forward numbering using () renaming (forward to translated)

open Numbering numbering using (Bounded)

module _ (S : Space) where
  open Over S using (Classification; Markov; K)
  open Coded S effective using (Kᶜ; coincide′; Markov₂; K₂; Kᶜ₂; coincide₂)

  -- In the two-case form, with no classical step.
  classes₂ : ∀ A → (Markov₂ A → K₂ A) × (Kᶜ₂ A → Markov₂ A) × (Kᶜ₂ A → K₂ A)
  classes₂ = coincide₂

  -- Read as membership in D_ω, through Levels.toDω.
  classes : Classical → ∀ A → (Markov A → K A) × (Kᶜ A → Markov A) × (Kᶜ A → K A)
  classes = coincide′

-- On a space whose finite intersections of basic opens the PX program m computes.
module Intersections (S : Space) (m : Code) (intersects : ∀ x → Meets (proj₁ m) (Space.E S x)) where
  open Space S using (E)
  open Over S using (Classification; Markov; module Cases; InOpen; cases; literal)
  open Coded S effective using (Kᶜ; coincide′; Markov₂; Kᶜ₂; backwards)

  -- The forward translation: the family of the test p is the PX program
  -- forwardᶜ m p, which `Forward.forwarder` computes from p.
  forwards : ∀ p A → Cases.MarkovBy p A → Cases.KBy Bounded (opens (forwardᶜ m p)) A
  forwards p A ok k x bound = transport to from (translated p k (E x) (A x) bound (ok x))
    where
      covering = λ q → covers m p k (E x) (intersects x) q
      opened = λ q → inopen S (forwardᶜ m p) k x q
      to = λ q hit → proj₂ (opened q) (proj₂ (covering q) hit)
      from = λ q hit → proj₁ (covering q) (proj₁ (opened q) hit)

  -- Each translation's code is computed from the other code by a fixed PX
  -- program, in the two-case form with no classical step.
  translations : ∀ A →
    (∀ p → Cases.MarkovBy p A → ∃ λ u → Cases.KBy Bounded (opens u) A ×
      Gives (forwarder (proj₁ m)) (proj₁ p) (proj₁ u)) ×
    (∀ u → Cases.KBy Bounded (opens u) A → ∃ λ p → Cases.MarkovBy p A × Gives backer (proj₁ u) (proj₁ p))
  translations A =
    (λ p ok → forwardᶜ m p , forwards p A ok , forwarding (proj₁ m) (proj₁ p)) ,
    (λ u ok → backwardᶜ u , backwards u A ok , backing (proj₁ u))

  -- The Markov classes are the K classes whose family is a PX program.
  equal₂ : ∀ A → (Markov₂ A → Kᶜ₂ A) × (Kᶜ₂ A → Markov₂ A)
  equal₂ A =
    (λ { (p , ok) → let u , ok′ , _ = proj₁ (translations A) p ok in u , ok′ }) ,
    (λ { (u , ok) → let p , ok′ , _ = proj₂ (translations A) u ok in p , ok′ })

  -- Read as membership in D_ω, through Levels.toDω.
  equal : Classical → ∀ A → (Markov A → Kᶜ A) × (Kᶜ A → Markov A)
  equal lem A =
    (λ { (p , ok) → forwardᶜ m p , λ k x bound →
      literal lem (forwards p A (λ x e name → cases (ok x e name)) k x bound) }) ,
    proj₁ (proj₂ (coincide′ lem A))

  -- Every point lies in a basic open: the intersection of no opens.
  covered : ∀ x → ∃ λ y → E x y
  covered x = let _ , v , _ , ev = proj₁ (intersects x Nil) (λ _ ()) in v , ev

  -- The two size bounds can use different units.
  module BoundedMachines (M : Machine) (acc : BoundedTranslation M) where
    open WithBounds M acc S using (module MO; markov-in; markov-out; k-in; k-out)

    transferred : ∀ A → (MO.Markov A → MO.Kolmogorov A) × (MO.Kolmogorov A → MO.Markov A)
    transferred A =
      (λ markov → k-out A (k-ν S A (proj₁ (equal₂ A) (markov-η S covered A (markov-in A markov))))) ,
      (λ coded → markov-out A (markov-ν S A (proj₂ (equal₂ A) (k-η S covered A (k-in A coded)))))

  module Machines (M : Machine) (acc : Acceptable M) = BoundedMachines M (additive acc)
