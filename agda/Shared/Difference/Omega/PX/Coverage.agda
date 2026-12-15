{-# OPTIONS --safe #-}

-- The family the PX program of the forward translation computes covers
-- what the Agda translation emits: a point lies in its open of rank q at
-- bound k exactly when the Agda enumeration emits at bound k an event of
-- rank q whose demands the point meets. The family's opens are basic opens
-- given by indices, and the Agda events finite lists of demands, so the two
-- are compared by the points they cover, which is all the K classes see.
module Shared.Difference.Omega.PX.Coverage where

open import Data.Bool using (true)
open import Data.Fin using (Fin; zero; toℕ)
open import Data.List using ([]; length; lookup)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Sum.Properties using (inj₂-injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Shared.Kernel.Syntax using (Tree; Nil; _∙_; numeral)
open import Shared.Difference.Omega.Programs using (reached)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Tables using (module Table)
open import Shared.Difference.Omega.PX.Run using (Gives)
open import Shared.Difference.Omega.PX.Codes using (Code; upto)
open import Shared.Difference.Omega.PX.Stages using (elements)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.Traces numbering using (module Simulation)
open import Shared.Difference.Omega.Tickets numbering using (module Check)
open import Shared.Difference.Omega.Enumerate numbering using (Covers; module Output; enumerate)
open import Shared.Difference.Omega.PX.Certificates using (module Cell)
open import Shared.Difference.Omega.PX.Grid using (untable; untable-onto)
open import Shared.Difference.Omega.PX.Score using (score; module Scored)
open import Shared.Difference.Omega.PX.Search using (cell; before; gather; gathered; every-cells)
open import Shared.Difference.Omega.PX.Forward using (checks; demands; chosen; choosing; runs; rest;
  layout; forwardᶜ)
open import Shared.Difference.Omega.PX.Transfer using (px; module Notions)

private
  infix 1 _↔_
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

  module Pn = Notions px

-- The certificates of the Agda translation are the tables the chooser accepts.
module Bridge (p : Code) (n : ℕ) (candidate : Fin n → Code) where
  open Simulation p n candidate using (module Stages; finite; number; canonical)
  open Stages using (Ticket; ticket)
  open Output p n candidate using (module Point)
  open Check p n candidate using (make)
  open Cell p n candidate using (recorded; module Demands)
  open Scored n using (values; scored)
  open Table n using (module Compare)

  private
    c : Fin n → Tree
    c a = proj₁ (candidate a)

  -- A candidate and a table read off a numeral, whose cells are records of
  -- their ranks, whose score is q, and whose demands the point meets.
  Accepts : (Tree → Set) → ℕ → Set
  Accepts E q = ∃ λ a → ∃ λ g → checks (proj₁ p) (c a) c (untable n n g) ≡ true ×
    score (untable n n g) ≡ q × Contains E (elements (demands (proj₁ p) (c a) c (untable n n g)))

  to-ticket : ∀ E q → Accepts E q → Point.TicketAt E q
  to-ticket E q (a , g , ok , s , has) = w , result , valid , needs
    where
      G = untable n n g

      ts : Table.Cell n → ℕ
      ts ((_ , i , j) , _) = proj₂ (G i j)

      w = make a (values G) ts

      result : Ticket.result w ≡ finite q
      result = cong inj₂ (trans (scored G) (cong ([] ,_) s))

      valid : Ticket.valid w
      valid ((zero , i , j) , zero) = proj₂ (recorded w ((zero , i , j) , zero) (proj₁ (G i j)))
        (proj₁ (every-cells (λ i j → cell (proj₁ p) (c a) (c i) (c j) (G i j))) ok i j)

      needs : Ticket.Needs w E
      needs ((zero , i , j) , zero) = proj₂ (Demands.needs a i j zero (proj₂ (G i j)) E)
        (proj₁ (gathered (λ j → before (proj₁ p) (c a) (c i) (c j) (G i j)) E)
          (proj₁ (gathered (λ i → gather (λ j → before (proj₁ p) (c a) (c i) (c j) (G i j))) E) has i) j)

  from-ticket : ∀ E q → Point.TicketAt E q → Accepts E q
  from-ticket E q (ticket a (inj₁ (_ , ())) ts , _)
  from-ticket E q (ticket a (inj₂ f) ts , atRank , valid , needs) = a , g , ok , s , has
    where
      w = ticket a (inj₂ f) ts

      G : Fin n → Fin n → ℕ × ℕ
      G i j = number (f ((zero , i , j) , zero)) , ts ((zero , i , j) , zero)

      g = proj₁ (untable-onto n n G)
      U = untable n n g

      same : ∀ i j → U i j ≡ G i j
      same = proj₂ (untable-onto n n G)

      holds : ∀ i j → cell (proj₁ p) (c a) (c i) (c j) (G i j) ≡ true
      holds i j = proj₁ (recorded w ((zero , i , j) , zero) (number (f ((zero , i , j) , zero))))
        (proj₁ (valid ((zero , i , j) , zero)) ,
          trans (proj₂ (valid ((zero , i , j) , zero))) (cong inj₁ (sym (canonical (f ((zero , i , j) , zero))))))

      ok : checks (proj₁ p) (c a) c U ≡ true
      ok = proj₂ (every-cells (λ i j → cell (proj₁ p) (c a) (c i) (c j) (U i j))) λ i j →
        subst (λ e → cell (proj₁ p) (c a) (c i) (c j) e ≡ true) (sym (same i j)) (holds i j)

      agrees : ∀ x → f x ≡ values U x
      agrees ((zero , i , j) , zero) =
        sym (trans (cong (λ e → finite (proj₁ e)) (same i j)) (canonical (f ((zero , i , j) , zero))))

      s : score U ≡ q
      s = cong proj₂ (trans (sym (trans (Compare.score f (values U) agrees) (scored U))) (inj₂-injective atRank))

      has : Contains E (elements (demands (proj₁ p) (c a) c U))
      has = proj₂ (gathered _ E) λ i → proj₂ (gathered _ E) λ j →
        subst (λ e → Contains E (elements (before (proj₁ p) (c a) (c i) (c j) e))) (sym (same i j))
          (proj₁ (Demands.needs a i j zero (ts ((zero , i , j) , zero)) E) (needs ((zero , i , j) , zero)))

-- m computes finite intersections of basic opens at the point E: on [F, j] it
-- gives basis indices, and E contains all of F exactly when it contains one.
Meets : Tree → (Tree → Set) → Set
Meets m E = ∀ F → Contains E (elements F) ↔ (∃ λ j → ∃ λ v → Gives m (F ∙ numeral j ∙ Nil) v × E v)

covers : ∀ m p k E → Meets (proj₁ m) E → ∀ q → Pn.Hits (forwardᶜ m p) k E q ↔ Covers (enumerate p k) E q
covers m p k E meets q = to , from
  where
    n = length (upto k)
    candidate = lookup (upto k)

    c : Fin n → Tree
    c a = proj₁ (candidate a)

    open Bridge p n candidate
    open Output p n candidate using (module Point)
    module P = Point E

    to : Pn.Hits (forwardᶜ m p) k E q → Covers (enumerate p k) E q
    to (i , v , ran , ev) =
      let F , y , eq , gm = proj₁ (runs (proj₁ m) (proj₁ p) k q i v) ran
          a , ok , s , isF , isy = chosen (proj₁ p) c q i eq
          gm′ = subst₂ (λ F y → Gives (proj₁ m) (F ∙ y ∙ Nil) v) isF isy gm
      in P.complete q (to-ticket E q (a , layout i , ok , s , proj₂ (meets _) (rest i , v , gm′ , ev)))

    from : Covers (enumerate p k) E q → Pn.Hits (forwardᶜ m p) k E q
    from hit =
      let a , g , ok , s , has = from-ticket E q (P.sound q hit)
          j , v , gm , ev = proj₁ (meets _) has
          x , dx = reached (toℕ a) g
          i , di = reached x j
          chose = choosing (proj₁ p) c q a g j i x di dx ok s
      in i , v , proj₂ (runs (proj₁ m) (proj₁ p) k q i v) (_ , _ , chose , gm) , ev
