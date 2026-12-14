{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Traces where

open import Shared.Difference.Examples using (module Binary)
open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.List using ([]; length; lookup)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; zero; suc; _<?_; _≤_; _≤′_; ≤′-step; ≤′-refl)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (≤⇒≤′; <⇒≤; ≮⇒≥; ≤-refl; ≤-trans)
open import Data.Product using (∃; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Relation.Nullary using (yes; no)

open Power ⊥ (λ ()) (λ ()) using (low)

module Simulation (p : Tree) (n : ℕ) (candidate : Fin n → Tree) where
  open Binary n using (module Omega; module OpenOmega)
  open Omega public using (module T; module L; Strategy)

  finite : ℕ → L.Rank
  finite q = inj₂ ([] , q)

  number : L.Rank → ℕ
  number (inj₂ (_ , q)) = q

  canonical : ∀ r → finite (number r) ≡ r
  canonical (inj₂ ([] , q)) = refl

  lift : Maybe ℕ → T.Rank
  lift nothing = inj₂ tt
  lift (just q) = inj₁ (finite q)

  index : Strategy → Tree
  index (a , (_ , i , j) , _) = copy p (candidate a) (candidate i) (candidate j)

  rank : Strategy → ℕ → T.Rank
  rank s j = lift (best p (index s) j)

  start : ∀ s → rank s 0 ≡ inj₂ tt
  start _ = refl

  move : ∀ r q → lift (better r q) ≡ lift r ⊎ T._≺_ (lift (better r q)) (lift r)
  move r nothing = inj₁ refl
  move nothing (just q) = inj₂ tt
  move (just r) (just q) with q <? r
  ... | yes lt = inj₂ (low (λ ()) lt)
  ... | no _ = inj₁ refl

  step : ∀ s j → rank s (suc j) ≡ rank s j ⊎ T._≺_ (rank s (suc j)) (rank s j)
  step s j = move (best p (index s) j) (report p (index s) j)

  genuine : ∀ e j q → best p e j ≡ just q → Test p e q
  genuine e (suc j) q eq = check (best p e j) (report p e j) refl refl eq
    where
      check : ∀ r t → best p e j ≡ r → report p e j ≡ t → better r t ≡ just q → Test p e q
      check r nothing prev _ refl = genuine e j q prev
      check nothing (just _) _ now refl = j , now
      check (just r) (just t) prev now b with t <? r
      ... | yes _ = j , trans now b
      ... | no _ = genuine e j q (trans prev b)

  Under : Maybe ℕ → ℕ → Set
  Under nothing q = ⊥
  Under (just r) q = r ≤ q

  new : ∀ r q → Under (better r (just q)) q
  new nothing _ = ≤-refl
  new (just r) q with q <? r
  ... | yes _ = ≤-refl
  ... | no ge = ≮⇒≥ ge

  keep : ∀ r t q → Under r q → Under (better r t) q
  keep r nothing q le = le
  keep (just r) (just t) q le with t <? r
  ... | yes lt = ≤-trans (<⇒≤ lt) le
  ... | no _ = le

  bound : ∀ e q → Test p e q → ∃ λ j → ∀ l → j ≤ l → Under (best p e l) q
  bound e q (s , hit) = suc s , λ l le → go (≤⇒≤′ le)
    where
      go : ∀ {l} → suc s ≤′ l → Under (best p e l) q
      go ≤′-refl rewrite hit = new (best p e s) q
      go {suc l} (≤′-step prev) = keep _ (report p e l) q (go prev)

  source : Strategy → ℕ → Tree
  source s j = candidate (T.source s (rank s j))

  dispatched : ∀ s j → batch (index s) j ≡ history (source s j) j
  dispatched s@(a , (Fin.zero , i , j) , z) t =
    trans (switch p (candidate a) (candidate i) (candidate j) t)
      (cong (λ e → history e t) (selected (best p (index s) t)))
    where
      selected : ∀ r → select r (candidate a) (candidate i) (candidate j) ≡
        candidate (T.source s (lift r))
      selected nothing = refl
      selected (just q) with q mod 2
      ... | Fin.zero = refl
      ... | Fin.suc Fin.zero = refl

  out : Fin n → ℕ → Tree → Set
  out i = Out (candidate i)

  module Open = OpenOmega out (λ i s → length (history (candidate i) s))
    (λ i s → lookup (history (candidate i) s)) (λ i s a → ∈-lookup a)
    (λ _ _ _ → locate)

  module Stages = Open.Stages rank

module Compile (p : Tree) (k : ℕ) = Simulation p (length (short k)) (lookup (short k))
