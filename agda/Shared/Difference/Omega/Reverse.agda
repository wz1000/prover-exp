{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Reverse where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Omega.Correctness
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Enumerate
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-refl)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)

_≟_ : (x y : Tree) → Dec (x ≡ y)
ø ≟ ø = yes refl
ø ≟ (_ · _) = no λ ()
(_ · _) ≟ ø = no λ ()
(x · y) ≟ (u · v) with x ≟ u | y ≟ v
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }

open import Data.List.Membership.DecPropositional _≟_ using (_∈?_; _∈_)

included : ∀ F xs → Dec (Contains (_∈ xs) F)
included [] xs = yes λ x ()
included (x ∷ F) xs with x ∈? xs | included F xs
... | yes h | yes t = yes λ { _ (here refl) → h ; y (there i) → t y i }
... | no ne | _ = no λ all → ne (all x (here refl))
... | _ | no ne = no λ all → ne (λ y i → all y (there i))

bounded : ∀ e F → Contains (W e) F → ∃ λ k → Contains (Out e k) F
bounded e [] seen = 0 , λ x ()
bounded e (x ∷ F) seen with seen x (here refl) | bounded e F (λ y mem → seen y (there mem))
... | k , h | l , t = k ⊔ l , λ
  { _ (here refl) → grows e (m≤m⊔n k l) h
  ; y (there i) → grows e (m≤n⊔m k l) (t y i)
  }

check : Maybe Event → List Tree → Maybe ℕ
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

probe : (ℕ → Stream) → Tree → Tree → Maybe ℕ
probe g e z = check (g (size e) (left z)) (history e (nat (right z)))

Hit : (ℕ → Stream) → Tree → ℕ → Set
Hit g e q = ∃ λ z → probe g e z ≡ just q

module Pull (g : ℕ → Stream) (e : Tree) (E : Point) (names : Names e E) where
  sound : ∀ q → Hit g e q → Covers (g (size e)) E q
  sound q (z , eq) =
    let F , hit , seen = accepted (g (size e) (left z)) (history e (nat (right z))) q eq
    in left z , F , hit , λ x mem → proj₁ names x (nat (right z) , seen x mem)

  complete : ∀ q → Covers (g (size e)) E q → Hit g e q
  complete q (t , F , hit , needs) =
    let k , seen = bounded e F (λ x mem → proj₂ names x (needs x mem))
    in (t · num k) , trans (cong (λ v → check v (history e (nat (num k)))) hit)
      (trans (cong (λ s → check (just (q , F)) (history e s)) (decode k))
        (accept q F (history e k) seen))

  correct : ∀ t → Correct (Covers (g (size e)) E) t → Correct (Hit g e) t
  correct t (least , none) =
    (λ r hit minimal → least r (sound r hit) (λ q found → minimal q (complete q found))) ,
    (λ miss → none (λ q found → miss q (complete q found)))

reverse : ∀ g E t → (∀ k → Bounded k E → Correct (Covers (g k) E) t) →
  ∀ e → Names e E → Correct (Hit g e) t
reverse g E t ok e name = Pull.correct g e E name t (ok (size e) (e , ≤-refl , name))
