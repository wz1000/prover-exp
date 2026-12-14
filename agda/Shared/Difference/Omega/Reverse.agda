{-# OPTIONS --safe #-}

open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Reverse (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.Programs using (Tree; _·_; num; nat; decode; left; right; module Inclusion)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Enumerate N
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-refl)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)

private
  included = Inclusion.included _≟_

bounded : ∀ e F → Contains (W e) F → ∃ λ k → Contains (Out e k) F
bounded e [] seen = 0 , λ x ()
bounded e (x ∷ F) seen with seen x (here refl) | bounded e F (λ y mem → seen y (there mem))
... | k , h | l , t = k ⊔ l , λ
  { _ (here refl) → grows e (m≤m⊔n k l) h
  ; y (there i) → grows e (m≤n⊔m k l) (t y i)
  }

check : Maybe Event → List Obs → Maybe ℕ
check nothing xs = nothing
check (just (q , F)) xs with included F xs
... | yes _ = just q
... | no _ = nothing

accept : ∀ q F xs → Contains (_∈ xs) F → check (just (q , F)) xs ≡ just q
accept q F xs all with included F xs
... | yes _ = refl
... | no ne = ⊥-elim (ne all)

accepted : ∀ v xs q → check v xs ≡ just q → ∃ λ F → v ≡ just (q , F) × Contains (_∈ xs) F
accepted (just (r , F)) xs q eq with included F xs | eq
... | yes all | refl = F , refl , all
... | no _ | ()

-- The length of the supplied index bounds the complexity of its point.
probe : (ℕ → Stream) → Code → Tree → Maybe ℕ
probe g e z = check (g (len e) (left z)) (history e (nat (right z)))

Hit : (ℕ → Stream) → Code → ℕ → Set
Hit g e q = ∃ λ z → probe g e z ≡ just q

module Pull (g : ℕ → Stream) (e : Code) (E : Point) (names : Names e E) where
  sound : ∀ q → Hit g e q → Covers (g (len e)) E q
  sound q (z , eq) =
    let F , hit , seen = accepted (g (len e) (left z)) (history e (nat (right z))) q eq
    in left z , F , hit , λ x mem → proj₁ names x (nat (right z) , seen x mem)

  complete : ∀ q → Covers (g (len e)) E q → Hit g e q
  complete q (t , F , hit , needs) =
    let k , seen = bounded e F (λ x mem → proj₂ names x (needs x mem))
    in (t · num k) , trans (cong (λ v → check v (history e (nat (num k)))) hit)
      (trans (cong (λ s → check (just (q , F)) (history e s)) (decode k))
        (accept q F (history e k) seen))

  correct : ∀ t → Correct (Covers (g (len e)) E) t → Correct (Hit g e) t
  correct t (least , none) =
    (λ r hit minimal → least r (sound r hit) (λ q found → minimal q (complete q found))) ,
    (λ miss → none (λ q found → miss q (complete q found)))

reverse : ∀ g E t → (∀ k → Bounded k E → Correct (Covers (g k) E) t) →
  ∀ e → Names e E → Correct (Hit g e) t
reverse g E t ok e name = Pull.correct g e E name t (ok (len e) (e , ≤-refl , name))
