{-# OPTIONS --safe #-}

-- Level ω of the difference hierarchy as defined by M. Hoyrup, "Topological
-- aspects of representations in computable analysis", habilitation, Université
-- de Lorraine, 2023, p. 59: the sets ⋃_{n<ω} A_{2n+1} \ A_{2n} for a growing
-- family (A_n) of open sets, effective when (A_n) is a computable sequence of
-- effective opens. Membership of one point is read here as a property of the
-- sequence of propositions "x ∈ A_n".
module Shared.Difference.Omega.Levels where

open import Shared.Difference.Omega.Numbering using (Correct)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective; toℕ-fromℕ<)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; _/_; _%_)
open import Data.Nat.DivMod using (_mod_; [m+kn]%n≡m%n; m≡m%n+[m/n]*n)
open import Data.Nat.Properties using
  (≤-refl; ≤-trans; ≤-pred; ≤-reflexive; m≤n⇒m≤1+n; m≤n⇒m<n∨m≡n; <-cmp; n≮0; <⇒≤)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

odd : Fin 2
odd = Fin.suc Fin.zero

Growing : (ℕ → Set) → Set
Growing A = ∀ n → A n → A (suc n)

-- x ∈ ⋃_n A_{2n+1} \ A_{2n}
Dω : (ℕ → Set) → Set
Dω A = ∃ λ n → A (1 + n * 2) × ¬ A (n * 2)

-- The growing family of unions A_m = ⋃_{r ≤ m} H_r of any sequence.
Upto : (ℕ → Set) → ℕ → Set
Upto H m = ∃ λ r → r ≤ m × H r

growing : ∀ H → Growing (Upto H)
growing H n (r , le , hit) = r , m≤n⇒m≤1+n le , hit

respects : ∀ {H H′ : ℕ → Set} → (∀ q → H q → H′ q) → (∀ q → H′ q → H q) →
  Dω (Upto H) → Dω (Upto H′)
respects to from (n , (r , le , hit) , outside) =
  n , (r , le , to r hit) , λ { (q , le′ , found) → outside (q , le′ , from q found) }

Least : (ℕ → Set) → ℕ → Set
Least H r = H r × (∀ q → H q → q < r → ⊥)

Classical : Set₁
Classical = (P : Set) → Dec P

odd-mod : ∀ n → (1 + n * 2) mod 2 ≡ odd
odd-mod n = toℕ-injective (trans (toℕ-fromℕ< _) ([m+kn]%n≡m%n 1 n 2))

halve : ∀ r → r mod 2 ≡ odd → r ≡ 1 + (r / 2) * 2
halve r eq = trans (m≡m%n+[m/n]*n r 2) (cong (_+ (r / 2) * 2) remainder)
  where
    remainder : r % 2 ≡ 1
    remainder = trans (sym (toℕ-fromℕ< _)) (cong toℕ eq)

unique : ∀ {H r q} → Least H r → Least H q → r ≡ q
unique {r = r} {q} (hr , lr) (hq , lq) with <-cmp r q
... | tri< lt _ _ = ⊥-elim (lq r hr lt)
... | tri≈ _ eq _ = eq
... | tri> _ _ gt = ⊥-elim (lr q hq gt)

-- A point of D_ω has a least hit, and it is odd.
leastOdd : ∀ H → Dω (Upto H) → ∃ λ r → Least H r × r mod 2 ≡ odd
leastOdd H (n , (r , le , hit) , outside) with m≤n⇒m<n∨m≡n le
... | inj₁ lt = ⊥-elim (outside (r , ≤-pred lt , hit))
... | inj₂ refl = r , (hit , below) , odd-mod n
  where
    below : ∀ q → H q → q < r → ⊥
    below q hq lt = outside (q , ≤-pred lt , hq)

-- A least hit that is odd puts the point in D_ω.
oddLeast : ∀ H r → Least H r → r mod 2 ≡ odd → Dω (Upto H)
oddLeast H r (hit , below) eq =
  r / 2 , (r , ≤-reflexive (halve r eq) , hit) ,
  λ { (q , le , hq) → below q hq (subst (q <_) (sym (halve r eq)) (≤-trans (suc-mono le) ≤-refl)) }
  where
    suc-mono : ∀ {a b} → a ≤ b → suc a ≤ suc b
    suc-mono = Data.Nat.s≤s

private
  zeroOdd : Fin.zero ≡ odd → ⊥
  zeroOdd ()

  onLeast : ∀ H t → (t ≡ odd → Dω (Upto H)) → (Dω (Upto H) → t ≡ odd) →
    ∀ r → H r → (∀ q → H q → q < r → ⊥) → r mod 2 ≡ t
  onLeast H t toD fromD r hit below with r mod 2 in parity
  ... | Fin.suc Fin.zero = sym (fromD (oddLeast H r (hit , below) parity))
  onLeast H Fin.zero toD fromD r hit below | Fin.zero = refl
  onLeast H (Fin.suc Fin.zero) toD fromD r hit below | Fin.zero
    with leastOdd H (toD refl)
  ... | r′ , least′ , odd′ with unique (hit , below) least′
  ...   | refl = ⊥-elim (zeroOdd (trans (sym parity) odd′))

  onNone : ∀ H t → (t ≡ odd → Dω (Upto H)) → (∀ q → H q → ⊥) → Fin.zero ≡ t
  onNone H Fin.zero toD none = refl
  onNone H (Fin.suc Fin.zero) toD none with toD refl
  ... | _ , (r , _ , hit) , _ = ⊥-elim (none r hit)

-- From the definition to the two cases, constructively.
fromDω : ∀ H t → (t ≡ odd → Dω (Upto H)) → (Dω (Upto H) → t ≡ odd) → Correct H t
fromDω H t toD fromD = onLeast H t toD fromD , onNone H t toD

-- Membership in D_ω forces the odd answer, constructively.
toOdd : ∀ H t → Correct H t → Dω (Upto H) → t ≡ odd
toOdd H t (onLeast , _) member =
  let r , (hit , below) , parity = leastOdd H member
  in trans (sym (onLeast r hit below)) parity

minimise : Classical → ∀ H r → H r → ∃ (Least H)
minimise lem H r hit = go r r ≤-refl hit
  where
    go : ∀ fuel r → r ≤ fuel → H r → ∃ (Least H)
    go fuel r le hit with lem (∃ λ q → q < r × H q)
    go fuel r le hit | no none = r , hit , λ q hq lt → none (q , lt , hq)
    go zero r le hit | yes (q , lt , _) = ⊥-elim (n≮0 (≤-trans lt le))
    go (suc f) r le hit | yes (q , lt , hq) = go f q (≤-pred (≤-trans lt le)) hq

-- The odd answer puts the point in D_ω, using excluded middle. This is the one
-- classical step between the two-case form and the definition above.
toDω : Classical → ∀ H t → Correct H t → t ≡ odd → Dω (Upto H)
toDω lem H t (onLeast , onNone) isOdd with lem (∃ H)
... | no none = ⊥-elim (zeroOdd (trans (onNone (λ q hq → none (q , hq))) isOdd))
... | yes (r , hit) =
  let m , (hm , below) = minimise lem H r hit
  in oddLeast H m (hm , below) (trans (onLeast m hm below) isOdd)
