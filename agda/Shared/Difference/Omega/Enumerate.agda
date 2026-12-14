{-# OPTIONS --safe #-}

open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Enumerate (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Programs using (Tree; _·_; num; nat; decode; left; right)
open import Shared.Difference.Omega.Traces N using (module Simulation)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Tables using (module Table)
open import Shared.Difference.Omega.Tickets N using (module Check)
open import Data.Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; fromℕ<-toℕ)
open import Data.List using (List; length; lookup)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _<?_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)

-- A rank with a finite list of demands, read as the basic open ⋂_{u∈F} B_u.
Event = ℕ × List Obs
Stream = Tree → Maybe Event

Covers : Stream → Point → ℕ → Set
Covers emit E q = ∃ λ t → ∃ λ F → emit t ≡ just (q , F) × Contains E F

guard : ∀ {P : Set} → Dec P → Event → Maybe Event
guard (yes _) v = just v
guard (no _) v = nothing

pass : ∀ {P} (d : Dec P) v → P → guard d v ≡ just v
pass (yes _) v ok = refl
pass (no ne) v ok = ⊥-elim (ne ok)

invert : ∀ {P} (d : Dec P) v u → guard d v ≡ just u → P × v ≡ u
invert (yes ok) v .v refl = ok , refl

choose : ∀ {n} → (Fin n → Stream) → ℕ → Stream
choose {n} f i with i <? n
... | no _ = λ _ → nothing
... | yes lt = f (fromℕ< lt)

access : ∀ {n} (f : Fin n → Stream) a z → choose f (nat (num (toℕ a))) z ≡ f a z
access {n} f a z = trans (cong (λ i → choose f i z) (decode (toℕ a))) atIndex
  where
    atIndex : choose f (toℕ a) z ≡ f a z
    atIndex with toℕ a <? n
    ... | no ne = ⊥-elim (ne (toℕ<n a))
    ... | yes lt = cong (λ i → f i z) (fromℕ<-toℕ a lt)

chosen : ∀ {n} (f : Fin n → Stream) i z u → choose f i z ≡ just u → ∃ λ a → f a z ≡ just u
chosen {n} f i z u eq with i <? n
... | no _ = ⊥-elim (impossible eq)
  where
    impossible : nothing ≡ just u → Data.Empty.⊥
    impossible ()
... | yes lt = fromℕ< lt , eq

module Output (p : Code) (n : ℕ) (candidate : Fin n → Code) where
  open Simulation p n candidate
  open Stages using (Ticket; ticket)
  open Table n hiding (finite; number; canonical)
  open Check p n candidate

  value : Fin n → Tree → Event
  value a z = number (Ticket.result (make a (ranks z) (times z))) , required a (times z)

  opaque
    accepts : ∀ a z → Dec (Ticket.valid (make a (ranks z) (times z)))
    accepts a z = valid? a (ranks z) (times z)

  attempt : Fin n → Tree → Maybe Event
  attempt a z = guard (accepts a z) (value a z)

  emit : Stream
  emit t = choose attempt (nat (left t)) (right t)

  module Point (E : Obs → Set) where
    TicketAt : ℕ → Set
    TicketAt q = ∃ λ w → Ticket.result w ≡ finite q × Ticket.valid w × Ticket.Needs w E

    sound : ∀ q → Covers emit E q → TicketAt q
    sound q (t , F , hit , seen) = witness (proj₁ selected) (right t) (proj₂ selected)
      where
        selected = chosen attempt (nat (left t)) (right t) (q , F) hit
        witness : ∀ a z → attempt a z ≡ just (q , F) → TicketAt q
        witness a z same =
          let w = make a (ranks z) (times z)
              ok , agree = invert (accepts a z) (value a z) (q , F) same
          in w , trans (sym (canonical (Ticket.result w))) (cong finite (cong proj₁ agree)) ,
            ok , from-list a (ranks z) (times z) E (subst (Contains E) (sym (cong proj₂ agree)) seen)

    complete : ∀ q → TicketAt q → Covers emit E q
    complete q (ticket a (inj₁ (_ , ())) ts , _)
    complete q (ticket a (inj₂ f) ts , atRank , valid , needs) =
      (num (toℕ a) · code) , required a (times code) ,
      trans (access attempt a code) (trans (pass (accepts a code) (value a code)
        (preserves valid)) (cong (λ r → just (r , required a (times code)))
          (cong number (trans score atRank)))) , observations E needs
      where open RoundTrip a f ts

-- Every certificate is tried against every candidate of length at most k.
enumerate : Code → ℕ → Stream
enumerate p k = Output.emit p (length (upto k)) (lookup (upto k))
