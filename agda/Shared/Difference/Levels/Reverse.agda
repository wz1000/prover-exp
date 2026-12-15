{-# OPTIONS --safe #-}

-- From a family of opens for every bound to an index test, at any
-- presentation: the length of the supplied index bounds the complexity of its
-- point, and a rank is reported once the index has enumerated every demand of
-- an open of that rank. Nothing about the order is used.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Levels.Presentation using (Presentation; module Level)

module Shared.Difference.Levels.Reverse (N : Numbering) (P : Presentation) where

open Numbering N
open Presentation P using (Rank)
open Level P using (Correct)
open import Shared.Difference.Omega.Programs using (Tree; _·_; num; nat; decode; left; right; module Inclusion)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Reverse N using (bounded)
open import Data.Empty using (⊥-elim)
open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Relation.Nullary using (yes; no)

-- A rank with a finite list of demands, read as the basic open ⋂_{u∈F} B_u.
Event = Rank × List Obs
Stream = Tree → Maybe Event

Covers : Stream → Point → Rank → Set
Covers emit E β = ∃ λ z → ∃ λ F → emit z ≡ just (β , F) × Contains E F

private
  included = Inclusion.included _≟_

check : Maybe Event → List Obs → Maybe Rank
check nothing xs = nothing
check (just (β , F)) xs with included F xs
... | yes _ = just β
... | no _ = nothing

accept : ∀ β F xs → Contains (_∈ xs) F → check (just (β , F)) xs ≡ just β
accept β F xs all with included F xs
... | yes _ = refl
... | no ne = ⊥-elim (ne all)

accepted : ∀ v xs β → check v xs ≡ just β →
  ∃ λ F → v ≡ just (β , F) × Contains (_∈ xs) F
accepted (just (r , F)) xs β eq with included F xs | eq
... | yes all | refl = F , refl , all
... | no _ | ()

probe : (ℕ → Stream) → Code → Tree → Maybe Rank
probe g e z = check (g (len e) (left z)) (history e (nat (right z)))

Hit : (ℕ → Stream) → Code → Rank → Set
Hit g e β = ∃ λ z → probe g e z ≡ just β

module Pull (g : ℕ → Stream) (e : Code) (E : Point) (names : Names e E) where
  sound : ∀ β → Hit g e β → Covers (g (len e)) E β
  sound β (z , eq) =
    let F , hit , seen = accepted (g (len e) (left z)) (history e (nat (right z))) β eq
    in left z , F , hit , λ x mem → proj₁ names x (nat (right z) , seen x mem)

  complete : ∀ β → Covers (g (len e)) E β → Hit g e β
  complete β (t , F , hit , needs) =
    let k , seen = bounded e F (λ x mem → proj₂ names x (needs x mem))
    in (t · num k) , trans (cong (λ v → check v (history e (nat (num k)))) hit)
      (trans (cong (λ s → check (just (β , F)) (history e s)) (decode k))
        (accept β F (history e k) seen))

  correct : ∀ t → Correct (Covers (g (len e)) E) t → Correct (Hit g e) t
  correct t (least , none) =
    (λ r hit minimal → least r (sound r hit) (λ q found → minimal q (complete q found))) ,
    (λ miss → none (λ q found → miss q (complete q found)))

reverse : ∀ g E t → (∀ k → Bounded k E → Correct (Covers (g k) E) t) →
  ∀ e → Names e E → Correct (Hit g e) t
reverse g E t ok e name = Pull.correct g e E name t (ok (len e) (e , ≤-refl , name))
