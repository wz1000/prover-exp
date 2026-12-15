{-# OPTIONS --safe #-}

-- The reports a requirement reads: by each stage t, the least rank below t
-- among the opens of its family, enumerated by the trees of size at most t,
-- whose demands a fixed point meets. A report is a hit, no hit enumerated by
-- then lies below it, it exists once a hit is enumerated, and from stage to
-- stage it stays or falls in the order of the construction.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)

module Shared.Difference.Separation.Reports (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open Numbering N using (Obs)
open import Shared.Difference.Separation.Construction N tokens family bound
import Shared.Difference.Separation.Order as O
open import Shared.Difference.Omega.Programs using (short; size; listed; _·_)
open import Data.Bool using (Bool; true; false; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; upTo; filter; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-upTo⁺; ∈-upTo⁻; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no; ¬_)

open State

private
  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  true≢false : true ≡ false → ⊥
  true≢false ()

module Least (o : O.State) (i k : ℕ) (at : Obs → Bool) (zs : List Tree) where
  key = O.State.key o

  lesser-cases : ∀ m r {q} → lesser o m r ≡ just q → q ≡ r ⊎ m ≡ just q
  lesser-cases nothing r refl = inj₁ refl
  lesser-cases (just p) r eq with key r O.≺? key p
  ... | yes _ = inj₁ (sym (just-injective eq))
  ... | no _ = inj₂ eq

  lesser-some : ∀ m r → ∃ λ q → lesser o m r ≡ just q
  lesser-some nothing r = r , refl
  lesser-some (just p) r with key r O.≺? key p
  ... | yes _ = r , refl
  ... | no _ = p , refl

  lesser-r : ∀ m r {q} → lesser o m r ≡ just q → ¬ (key r O.≺ key q)
  lesser-r nothing r refl = O.≺-irrefl
  lesser-r (just p) r eq with key r O.≺? key p
  lesser-r (just p) r refl | yes _ = O.≺-irrefl
  lesser-r (just p) r refl | no rp = rp

  lesser-m : ∀ p r {q} → lesser o (just p) r ≡ just q → ¬ (key p O.≺ key q)
  lesser-m p r eq with key r O.≺? key p
  lesser-m p r refl | yes rp = λ pr → O.≺-irrefl (O.≺-trans rp pr)
  lesser-m p r refl | no _ = O.≺-irrefl

  hits-sound : ∀ r zs′ → hits i k at r zs′ ≡ true → ∃ λ z → z ∈ zs′ × hitIn at (family i k r z) ≡ true
  hits-sound r (z ∷ zs′) eq with hitIn at (family i k r z) in h
  ... | true = z , here refl , h
  ... | false with hits-sound r zs′ eq
  ...   | z′ , m , h′ = z′ , there m , h′

  hits-complete : ∀ r zs′ {z} → z ∈ zs′ → hitIn at (family i k r z) ≡ true → hits i k at r zs′ ≡ true
  hits-complete r (z ∷ zs′) (here refl) h rewrite h = refl
  hits-complete r (z ∷ zs′) (there m) h with hitIn at (family i k r z)
  ... | true = refl
  ... | false = hits-complete r zs′ m h

  some : ∀ rs {r} → r ∈ rs → hits i k at r zs ≡ true → ∃ λ q → leastIn o i k at zs rs ≡ just q
  some (x ∷ rs) m h with hits i k at x zs in hx
  ... | true = lesser-some (leastIn o i k at zs rs) x
  some (x ∷ rs) (here refl) h | false = ⊥-elim (true≢false (trans (sym h) hx))
  some (x ∷ rs) (there m) h | false = some rs m h

  hit : ∀ rs {q} → leastIn o i k at zs rs ≡ just q → q ∈ rs × hits i k at q zs ≡ true
  hit (x ∷ rs) eq with hits i k at x zs in hx
  ... | true with lesser-cases (leastIn o i k at zs rs) x eq
  ...   | inj₁ refl = here refl , hx
  ...   | inj₂ e = let m , h = hit rs e in there m , h
  hit (x ∷ rs) eq | false = let m , h = hit rs eq in there m , h

  min : ∀ rs {q} → leastIn o i k at zs rs ≡ just q → ∀ {r} → r ∈ rs → hits i k at r zs ≡ true →
    ¬ (key r O.≺ key q)
  min (x ∷ rs) {q} eq {r} m h with hits i k at x zs in hx
  min (x ∷ rs) {q} eq {r} (here refl) h | true = lesser-r (leastIn o i k at zs rs) x eq
  min (x ∷ rs) {q} eq {r} (there m) h | true with some rs m h
  ... | p , ep = byCases (O.compare (key p) (key q))
    where
      below : ¬ (key r O.≺ key p)
      below = min rs ep m h
      notP : ¬ (key p O.≺ key q)
      notP = lesser-m p x (trans (cong (λ n → lesser o n x) (sym ep)) eq)
      byCases : key p O.≺ key q ⊎ key p ≡ key q ⊎ key q O.≺ key p → ¬ (key r O.≺ key q)
      byCases (inj₁ pq) _ = notP pq
      byCases (inj₂ (inj₁ pq)) rq = below (subst (key r O.≺_) (sym pq) rq)
      byCases (inj₂ (inj₂ qp)) rq = below (O.≺-trans rq qp)
  min (x ∷ rs) {q} eq {r} (here refl) h | false = ⊥-elim (true≢false (trans (sym h) hx))
  min (x ∷ rs) {q} eq {r} (there m) h | false = min rs eq m h

private
  short-size : ∀ t {z} → z ∈ short t → size z ≤ t
  short-size zero (here refl) = z≤n
  short-size (suc t) (here refl) = z≤n
  short-size (suc t) (there m) =
    proj₂ (∈-filter⁻ (λ e → size e ℕₚ.≤? suc t) {xs = cartesianProductWith _·_ (short t) (short t)} m)

  short-more : ∀ t {z} → z ∈ short t → z ∈ short (suc t)
  short-more t m = listed (suc t) _ (ℕₚ.m≤n⇒m≤1+n (short-size t m))

  upTo-more : ∀ t {r} → r ∈ upTo t → r ∈ upTo (suc t)
  upTo-more t m = ∈-upTo⁺ (ℕₚ.m≤n⇒m≤1+n (∈-upTo⁻ m))

-- Keys of codes below the stage are those of the order.
keyAt : ∀ t {c} → c < t → O.State.key (order (states t)) c ≡ Built.keyOf c
keyAt t {c} lt = trans (cong (λ o → O.State.key o c) (ordered t))
  (Built.final t (ℕₚ.<-≤-trans lt (ℕₚ.≤-trans (ℕₚ.m≤m*n t 2) (Built.counted t))))

-- The report of family i at bound k on the point at, by stage t.
opaque
  report : ℕ → ℕ → (Obs → Bool) → ℕ → Maybe ℕ
  report i k at t = least (order (states t)) t i k at

opaque
  unfolding report

  -- A report is a hit.
  reported : ∀ i k at t {r} → report i k at t ≡ just r →
    r < t × ∃ λ z → size z ≤ t × hitIn at (family i k r z) ≡ true
  reported i k at t eq =
    let m , h = Least.hit (order (states t)) i k at (short t) (upTo t) eq
        z , mz , hz = Least.hits-sound (order (states t)) i k at (short t) _ (short t) h
    in ∈-upTo⁻ m , z , short-size t mz , hz

  -- Once a hit is enumerated there is a report, at or below it.
  reports : ∀ i k at t {r z} → r < t → size z ≤ t → hitIn at (family i k r z) ≡ true →
    ∃ λ q → report i k at t ≡ just q × ¬ (Built.keyOf r O.≺ Built.keyOf q)
  reports i k at t {r} {z} lt sz hz =
    let q , eq = Least.some o i k at (short t) (upTo t) (∈-upTo⁺ lt) hr
    in q , eq , λ rq → Least.min o i k at (short t) (upTo t) eq (∈-upTo⁺ lt) hr
      (subst₂ O._≺_ (sym (keyAt t lt)) (sym (keyAt t (proj₁ (reported i k at t eq)))) rq)
    where
      o : O.State
      o = order (states t)
      hr : hits i k at r (short t) ≡ true
      hr = Least.hits-complete o i k at (short t) r (short t) (listed t z sz) hz

-- From stage to stage a report stays or falls.
settles : ∀ i k at t {r} → report i k at t ≡ just r →
  ∃ λ q → report i k at (suc t) ≡ just q × (q ≡ r ⊎ Built.keyOf q O.≺ Built.keyOf r)
settles i k at t {r} eq =
  let lt , z , sz , hz = reported i k at t eq
      q , eq′ , notBelow = reports i k at (suc t) (ℕₚ.m≤n⇒m≤1+n lt) (ℕₚ.m≤n⇒m≤1+n sz) hz
  in q , eq′ , byKeys q (O.compare (Built.keyOf q) (Built.keyOf r)) notBelow
  where
    byKeys : ∀ q → Built.keyOf q O.≺ Built.keyOf r ⊎ Built.keyOf q ≡ Built.keyOf r ⊎ Built.keyOf r O.≺ Built.keyOf q →
      ¬ (Built.keyOf r O.≺ Built.keyOf q) → q ≡ r ⊎ Built.keyOf q O.≺ Built.keyOf r
    byKeys q (inj₁ qr) _ = inj₂ qr
    byKeys q (inj₂ (inj₁ same)) _ = inj₁ (Built.injective same)
    byKeys q (inj₂ (inj₂ rq)) nb = ⊥-elim (nb rq)
