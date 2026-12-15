{-# OPTIONS --safe #-}

-- Tree programs that compare codes and give slots at ω·2, with 2n for n and
-- 2n + 1 for ω + n, and at ω², with the diagonal enumeration of pairs. Two
-- numbers are compared by dropping the first from the second; a parity is
-- read by a branch. So both presentations are computed by tree programs, and
-- the classes of Classes are related at them as at ω, with no hypothesis.
module Shared.Difference.Levels.TreeOrders where

open import Shared.Difference.Omega.Programs renaming (decode to natnum)
open import Shared.Difference.Levels.TreeSwitching using
  (Computed; bit; same; dropper; rights; dropped; module Classes)
open import Shared.Difference.Levels.Interleaved using
  (half; parity; by; chosen; parted; halves; halver; parities)
import Shared.Difference.Levels.OmegaTwo as Two
import Shared.Difference.Levels.OmegaSquared as Sq
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.Maybe using (just; nothing)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat as ℕ using (ℕ; _+_; _∸_; _≤_; _<_; _<?_)
open import Data.Nat.Properties as ℕₚ using
  (≤-refl; +-mono-<; +-monoʳ-<; +-mono-≤; +-monoʳ-≤; +-suc; m≤n⇒m∸n≡0; ≮⇒≥; <⇒≢; ≤⇒≯)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

zeroBit oneBit : Tree
zeroBit = const (ø · ø)
oneBit = const ((ø · ø) · ø)

-- On x · y, whether the number of x is below that of y.
less : Tree
less = branch (dropper ∘ pair snd fst) (pair zeroBit (pair oneBit oneBit))

bit-iff : ∀ {A B : Set} → (A → B) → (B → A) → (da : Dec A) (db : Dec B) → bit da ≡ bit db
bit-iff f g (yes a) (yes b) = refl
bit-iff f g (yes a) (no nb) = ⊥-elim (nb (f a))
bit-iff f g (no na) (yes b) = ⊥-elim (na (g b))
bit-iff f g (no na) (no nb) = refl

private
  natRight : ∀ t → nat (right t) ≡ ℕ.pred (nat t)
  natRight ø = refl
  natRight (a · b) = refl

  natRights : ∀ n t → nat (rights n t) ≡ nat t ∸ n
  natRights ℕ.zero t = refl
  natRights (ℕ.suc n) t = trans (natRight (rights n t))
    (trans (cong ℕ.pred (natRights n t)) (ℕₚ.pred[m∸n]≡m∸[1+n] (nat t) n))

  decide : ∀ m n t → nat t ≡ n ∸ m → read (select (read t) (ø · ø) ((ø · ø) · ø) ((ø · ø) · ø)) ≡ just (bit (m <? n))
  decide m n ø eq with m <? n
  ... | yes lt = ⊥-elim (<⇒≢ (ℕₚ.m<n⇒0<n∸m lt) eq)
  ... | no _ = refl
  decide m n (a · b) eq with m <? n
  ... | yes _ = cong read (same (nat a) (ø · ø) _)
  ... | no ge with trans eq (m≤n⇒m∸n≡0 (≮⇒≥ ge))
  ...   | ()

lessens : ∀ x y → read (run less (x · y)) ≡ just (bit (nat x <? nat y))
lessens x y =
  trans (cong (λ t → read (select (read t) (ø · ø) ((ø · ø) · ø) ((ø · ø) · ø))) (dropped y x))
    (decide (nat x) (nat y) (rights (nat x) y) (natRights (nat x) y))

decomp : ∀ c → c ≡ toℕ (parity c) + (half c + half c)
decomp ℕ.zero = refl
decomp (ℕ.suc ℕ.zero) = refl
decomp (ℕ.suc (ℕ.suc c)) = trans (cong (λ k → ℕ.suc (ℕ.suc k)) (decomp c))
  (sym (trans (ℕₚ.+-suc p (h + ℕ.suc h))
    (trans (cong (λ k → ℕ.suc (p + k)) (ℕₚ.+-suc h h)) (cong ℕ.suc (ℕₚ.+-suc p (h + h))))))
  where
    p = toℕ (parity c)
    h = half c

-- Two numbers of one parity compare as their halves.
bitHalf : ∀ c d → parity c ≡ parity d → bit (c <? d) ≡ bit (half c <? half d)
bitHalf c d same-parity = bit-iff to from (c <? d) (half c <? half d)
  where
    c′ = toℕ (parity c) + (half c + half c)
    d′ = toℕ (parity c) + (half d + half d)

    eqc : c ≡ c′
    eqc = decomp c
    eqd : d ≡ d′
    eqd = trans (decomp d) (cong (λ p → toℕ p + (half d + half d)) (sym same-parity))

    from : half c < half d → c < d
    from lt = subst₂ _<_ (sym eqc) (sym eqd) (+-monoʳ-< (toℕ (parity c)) (+-mono-< lt lt))

    to : c < d → half c < half d
    to lt with half c <? half d
    ... | yes yes′ = yes′
    ... | no ge = ⊥-elim (≤⇒≯ back lt)
      where
        back : d ≤ c
        back = subst₂ _≤_ (sym eqd) (sym eqc)
          (+-monoʳ-≤ (toℕ (parity c)) (+-mono-≤ (≮⇒≥ ge) (≮⇒≥ ge)))

-- ω·2 with 2n for n and 2n + 1 for ω + n.
lt₂ : Tree
lt₂ = branch (pair fst (const ø))
  (pair zeroBit
    (pair (branch (pair snd (const ø)) (pair zeroBit (pair less oneBit)))
          (branch (pair snd (const ø)) (pair zeroBit (pair zeroBit less)))))

private
  core₂ : ∀ x y → read (by (parity (nat x)) (by (parity (nat y)) (run less (x · y)) ((ø · ø) · ø))
      (by (parity (nat y)) (ø · ø) (run less (x · y)))) ≡ just (bit (Two.split (nat x) Two.<? Two.split (nat y)))
  core₂ x y rewrite parted (nat x) | parted (nat y) with parity (nat x) in px | parity (nat y) in py
  ... | zero | zero = trans (lessens x y) (cong just (bitHalf (nat x) (nat y) (trans px (sym py))))
  ... | zero | suc zero = refl
  ... | suc zero | zero = refl
  ... | suc zero | suc zero = trans (lessens x y) (cong just (bitHalf (nat x) (nat y) (trans px (sym py))))

ordered₂ : ∀ x y → read (run lt₂ (x · y)) ≡ just (bit (Two.split (nat x) Two.<? Two.split (nat y)))
ordered₂ x y = trans
  (cong read (trans (chosen (nat x) (ø · ø) _ _)
    (cong₂ (by (parity (nat x))) (chosen (nat y) (ø · ø) _ _) (chosen (nat y) (ø · ø) _ _))))
  (core₂ x y)

-- The parity of the half of a number, as 0 or 1 nodes.
halfParity : Tree
halfParity = branch (pair halver (const ø)) (pair (const ø) (pair (const ø) (const (ø · ø))))

sl₂ : Tree
sl₂ = branch (pair ø (const ø))
  (pair (const ø) (pair halfParity (pair (const ø) (pair (const ø) halfParity))))

natBy : ∀ b → nat (by b ø (ø · ø)) ≡ toℕ b
natBy zero = refl
natBy (suc zero) = refl

halfParities : ∀ x → nat (run halfParity x) ≡ toℕ (parity (half (nat x)))
halfParities x = trans (cong nat (trans (cong (λ n → select (just n) ø ø (ø · ø)) (halves x))
  (chosen (half (nat x)) ø ø (ø · ø)))) (natBy (parity (half (nat x))))

lowerSlot : ∀ a → toℕ (Two.slot (inj₁ a)) ≡ toℕ (parity a)
lowerSlot a with a mod 2 | parities a
... | zero | eq = cong toℕ eq
... | suc zero | eq = cong toℕ eq

upperSlot : ∀ a → toℕ (Two.slot (inj₂ a)) ≡ 2 + toℕ (parity a)
upperSlot a with a mod 2 | parities a
... | zero | eq = cong (λ p → 2 + toℕ p) eq
... | suc zero | eq = cong (λ p → 2 + toℕ p) eq

slotted₂ : ∀ x → nat (run sl₂ x) ≡ toℕ (Two.slot (Two.split (nat x)))
slotted₂ x = trans (cong nat (chosen (nat x) ø _ _)) (byCase (parity (nat x)) refl)
  where
    byCase : ∀ p → parity (nat x) ≡ p →
      nat (by p (run halfParity x) (ø · (ø · run halfParity x))) ≡ toℕ (Two.slot (Two.split (nat x)))
    byCase zero eq rewrite parted (nat x) | eq =
      trans (halfParities x) (sym (lowerSlot (half (nat x))))
    byCase (suc zero) eq rewrite parted (nat x) | eq =
      trans (cong (λ k → 2 + k) (halfParities x)) (sym (upperSlot (half (nat x))))

computed₂ : Computed Two.omega·2 Two.slot
computed₂ = record
  { rank = Two.split
  ; decodes = λ _ → refl
  ; lt = lt₂
  ; sl = sl₂
  ; compares = ordered₂
  ; slots = slotted₂
  }

-- The classes of Classes at ω·2, for tree programs.
module AtTwo = Classes Two.omega·2 Two.normal computed₂

-- ω² with the diagonal enumeration of pairs.
private
  firstOf secondOf : Tree → Tree
  firstOf f = fst ∘ (diagonalPair ∘ f)
  secondOf f = snd ∘ (diagonalPair ∘ f)

ltSq : Tree
ltSq = branch (less ∘ pair (firstOf fst) (firstOf snd))
  (pair zeroBit
    (pair (branch (less ∘ pair (firstOf snd) (firstOf fst))
            (pair zeroBit (pair (less ∘ pair (secondOf fst) (secondOf snd)) zeroBit)))
      oneBit))

lessNum : ∀ a b → read (run less (num a · num b)) ≡ just (bit (a <? b))
lessNum a b =
  trans (lessens (num a) (num b)) (cong₂ (λ k l → just (bit (k <? l))) (natnum a) (natnum b))

sqLess : ∀ i n j m → i < j → bit ((i , n) Sq.<? (j , m)) ≡ 1
sqLess i n j m lt with i <? j | i ℕ.≟ j | n <? m
... | yes _ | _ | _ = refl
... | no ¬lt | _ | _ = ⊥-elim (¬lt lt)

sqMore : ∀ i n j m → j < i → bit ((i , n) Sq.<? (j , m)) ≡ 0
sqMore i n j m gt with i <? j | i ℕ.≟ j | n <? m
... | yes lt | _ | _ = ⊥-elim (ℕₚ.<-asym lt gt)
... | no _ | yes refl | _ = ⊥-elim (ℕₚ.<-irrefl refl gt)
... | no _ | no _ | _ = refl

sqSame : ∀ i n m → bit ((i , n) Sq.<? (i , m)) ≡ bit (n <? m)
sqSame i n m with i <? i | i ℕ.≟ i | n <? m
... | yes lt | _ | _ = ⊥-elim (ℕₚ.<-irrefl refl lt)
... | no _ | yes _ | yes _ = refl
... | no _ | yes _ | no _ = refl
... | no _ | no ne | _ = ⊥-elim (ne refl)

decideSq : ∀ i n j m (r3 : Tree) (d1 : Dec (i < j)) (d2 : Dec (j < i)) → read r3 ≡ just (bit (n <? m)) →
  read (select (just (bit d1)) (ø · ø) (select (just (bit d2)) (ø · ø) r3 (ø · ø)) ((ø · ø) · ø)) ≡
    just (bit ((i , n) Sq.<? (j , m)))
decideSq i n j m r3 (yes lt) _ h3 = cong just (sym (sqLess i n j m lt))
decideSq i n j m r3 (no _) (yes gt) h3 = cong just (sym (sqMore i n j m gt))
decideSq i n j m r3 (no ¬lt) (no ¬gt) h3 with ℕₚ.<-cmp i j
... | tri< lt _ _ = ⊥-elim (¬lt lt)
... | tri> _ _ gt = ⊥-elim (¬gt gt)
... | tri≈ _ refl _ = trans h3 (cong just (sym (sqSame i n m)))

orderedSq : ∀ x y → read (run ltSq (x · y)) ≡ just (bit (diagonal (nat x) Sq.<? diagonal (nat y)))
orderedSq x y =
  trans (cong₂ (λ r1 r2 → read (select r1 (ø · ø) (select r2 (ø · ø) r3 (ø · ø)) ((ø · ø) · ø)))
    (lessNum i j) (lessNum j i))
  (decideSq i n j m r3 (i <? j) (j <? i) (lessNum n m))
  where
    i = proj₁ (diagonal (nat x))
    n = proj₂ (diagonal (nat x))
    j = proj₁ (diagonal (nat y))
    m = proj₂ (diagonal (nat y))
    r3 = run less (num n · num m)

slSq : Tree
slSq = branch (pair (snd ∘ diagonalPair) (const ø)) (pair (const ø) (pair (const ø) (const (ø · ø))))

slottedSq : ∀ x → nat (run slSq x) ≡ toℕ (Sq.slot (diagonal (nat x)))
slottedSq x = trans (cong nat (trans (cong (λ k → select (just k) ø ø (ø · ø)) (natnum n))
  (chosen n ø ø (ø · ø)))) (trans (natBy (parity n)) (cong toℕ (sym (parities n))))
  where n = proj₂ (diagonal (nat x))

computedSq : Computed Sq.omega² Sq.slot
computedSq = record
  { rank = diagonal
  ; decodes = λ _ → refl
  ; lt = ltSq
  ; sl = slSq
  ; compares = orderedSq
  ; slots = slottedSq
  }

-- The classes of Classes at ω², for tree programs.
module AtSquare = Classes Sq.omega² Sq.normal computedSq
