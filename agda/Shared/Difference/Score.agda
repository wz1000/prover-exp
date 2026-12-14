{-# OPTIONS --safe #-}

module Shared.Difference.Score where

open import Shared.Difference.Finite
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective; toℕ-fromℕ<; toℕ<n)
import Data.Fin.Properties as Fin
open import Data.List using (List; []; _∷_; _++_)
open import Data.Nat using (ℕ; suc; _+_; _*_; _≤_; _<_; z≤n)
open import Data.Nat.DivMod using (_mod_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Properties using
  (+-mono-≤; +-monoˡ-<; +-monoʳ-<; *-monoˡ-≤; ≤-refl; <-≤-trans)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst₂)
open import Relation.Nullary using (Dec; yes; no)

-- E contains just the allowed positive exponents.
module Power (E : Set) (_≺_ : E → E → Set) (_≟_ : (e f : E) → Dec (e ≡ f)) where
  Rank = List E × ℕ

  count : List E → E → ℕ
  count [] e = 0
  count (f ∷ fs) e with e ≟ f
  ... | yes _ = suc (count fs e)
  ... | no _ = count fs e

  counts : ∀ h k e → count (h ++ k) e ≡ count h e + count k e
  counts [] k e = refl
  counts (f ∷ fs) k e with e ≟ f
  ... | yes _ = cong suc (counts fs k e)
  ... | no _ = counts fs k e

  infix 4 _◁_
  data _◁_ : Rank → Rank → Set where
    low : ∀ {h k n m} → (∀ e → count h e ≤ count k e) → n < m → (h , n) ◁ (k , m)
    high : ∀ {h k n m} e → (∀ f → e ≺ f → count h f ≤ count k f) →
      count h e < count k e → (h , n) ◁ (k , m)

  infixl 6 _⊕_
  _⊕_ : Rank → Rank → Rank
  (h , n) ⊕ (k , m) = h ++ k , n + m

  left : ∀ {x y} z → x ◁ y → (x ⊕ z) ◁ (y ⊕ z)
  left {h , _} {k , _} (l , t) (low p q) = low
    (λ e → subst₂ _≤_ (sym (counts h l e)) (sym (counts k l e)) (+-mono-≤ (p e) ≤-refl))
    (+-monoˡ-< t q)
  left {h , _} {k , _} (l , t) (high e p q) = high e
    (λ f lt → subst₂ _≤_ (sym (counts h l f)) (sym (counts k l f)) (+-mono-≤ (p f lt) ≤-refl))
    (subst₂ _<_ (sym (counts h l e)) (sym (counts k l e)) (+-monoˡ-< (count l e) q))

  right : ∀ {x y} z → x ◁ y → (z ⊕ x) ◁ (z ⊕ y)
  right {h , _} {k , _} (l , t) (low p q) = low
    (λ e → subst₂ _≤_ (sym (counts l h e)) (sym (counts l k e)) (+-mono-≤ ≤-refl (p e)))
    (+-monoʳ-< t q)
  right {h , _} {k , _} (l , t) (high e p q) = high e
    (λ f lt → subst₂ _≤_ (sym (counts l h f)) (sym (counts l k f)) (+-mono-≤ ≤-refl (p f lt)))
    (subst₂ _<_ (sym (counts l h e)) (sym (counts l k e)) (+-monoʳ-< (count l e) q))

  tag : ∀ {m} → Rank → Fin m → Rank
  tag {m} (h , n) b = h , toℕ b + n * m

  colour : ∀ {c} → Rank → Fin (suc c)
  colour {c} (h , n) = n mod suc c

  read-tag : ∀ {c} r (b : Fin (suc c)) → colour (tag r b) ≡ b
  read-tag {c} (h , n) b = toℕ-injective
    (trans (toℕ-fromℕ< _) (trans ([m+kn]%n≡m%n (toℕ b) n (suc c)) (m<n⇒m%n≡m (toℕ<n b))))

  separate : ∀ {m x y} (a b : Fin m) → x ◁ y → tag x a ◁ tag y b
  separate {m} {h , n} {k , t} a b (low p q) =
    low p (<-≤-trans (+-monoˡ-< (n * m) (toℕ<n a)) (+-mono-≤ z≤n (*-monoˡ-≤ m q)))
  separate a b (high e p q) = high e p q

  sum : (s : Shape) → (⟦ s ⟧ → Rank) → Rank
  sum (axis 0) f = [] , 0
  sum (axis (ℕ.suc n)) f = f Fin.zero ⊕ sum (axis n) (λ i → f (Fin.suc i))
  sum (a ⊗ b) f = sum a λ i → sum b λ j → f (i , j)

  same : ∀ s {f g : ⟦ s ⟧ → Rank} → (∀ i → f i ≡ g i) → sum s f ≡ sum s g
  same (axis 0) p = refl
  same (axis (ℕ.suc n)) p = cong₂ _⊕_ (p Fin.zero) (same (axis n) (λ i → p (Fin.suc i)))
  same (a ⊗ b) p = same a (λ i → same b (λ j → p (i , j)))

  improve : ∀ s {f g : ⟦ s ⟧ → Rank} i → f i ◁ g i →
    (∀ j → i ≢ j → f j ≡ g j) → sum s f ◁ sum s g
  improve (axis (ℕ.suc n)) {f} {g} Fin.zero p eq
    rewrite same (axis n) {λ j → f (Fin.suc j)} {λ j → g (Fin.suc j)}
      (λ j → eq (Fin.suc j) λ ()) = left _ p
  improve (axis (ℕ.suc n)) (Fin.suc i) p eq rewrite eq Fin.zero (λ ()) =
    right _ (improve (axis n) i p (λ j ne → eq (Fin.suc j) (λ e → ne (Fin.suc-injective e))))
  improve (a ⊗ b) (i , j) p eq =
    improve a i (improve b j p (λ k ne → eq (i , k) (λ e → ne (cong proj₂ e))))
      (λ k ne → same b (λ l → eq (k , l) (λ e → ne (cong proj₁ e))))
