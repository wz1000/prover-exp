{-# OPTIONS --safe #-}

-- PX programs that compare codes and give slots at ω·2, with 2n for n and
-- 2n + 1 for ω + n, and at ω², with the diagonal enumeration of pairs. So
-- both presentations are computed by PX programs, and the classes of Classes
-- are related at them as at ω for PX programs, one interleaved index test at
-- ω·2 included.
module Shared.Difference.Levels.PXOrders where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.Nat as ℕ using (ℕ; _<_; _<?_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (<-cmp; <-asym)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes using (Small; small?)
open import Shared.Difference.Omega.PX.Stages using
  (comparer; compares; evener; evens; even; unpairer; unpairs; truth)
open import Shared.Difference.Levels.PXSwitching using (Computed; module Classes)
open import Shared.Difference.Levels.Interleaved using (half; parity; by; parted; parities)
open import Shared.Difference.Levels.TreeSwitching using (bit)
open import Shared.Difference.Levels.TreeOrders using (bitHalf; lowerSlot; upperSlot; sqLess; sqMore; sqSame)
import Shared.Difference.Levels.OmegaTwo as Two
import Shared.Difference.Levels.OmegaSquared as Sq

does-bit : ∀ {A B : Set} (da : Dec A) (db : Dec B) → bit da ≡ bit db → does da ≡ does db
does-bit (yes _) (yes _) _ = refl
does-bit (no _) (no _) _ = refl
does-bit (yes _) (no _) ()
does-bit (no _) (yes _) ()

isZero : Fin 2 → Bool
isZero zero = true
isZero (suc zero) = false

evenParity : ∀ n → even n ≡ isZero (parity n)
evenParity ℕ.zero = refl
evenParity (ℕ.suc ℕ.zero) = refl
evenParity (ℕ.suc (ℕ.suc n)) = evenParity n

evenZero : ∀ n → even n ≡ true → parity n ≡ zero
evenZero n eq with parity n | evenParity n
... | zero | _ = refl
... | suc zero | e = ⊥-elim (bad (trans (sym eq) e))
  where
    bad : true ≡ false → Data.Empty.⊥
    bad ()

oddOne : ∀ n → even n ≡ false → parity n ≡ suc zero
oddOne n eq with parity n | evenParity n
... | suc zero | _ = refl
... | zero | e = ⊥-elim (bad (trans (sym eq) e))
  where
    bad : false ≡ true → Data.Empty.⊥
    bad ()

opaque
  halverP : Tree
  halverP = program
    (split (V "arg") "self" "n"
      (split (V "n") "_" "m"
        (split (V "m") "_" "k" (K (atom "S") ⊗ (V "self" ⋆ (V "self" ⊗ V "k"))) (K Zero))
        (K Zero))
      (K Nil))

  halvesP : ∀ n → Gives halverP (halverP ∙ numeral n) (numeral (half n))
  halvesP ℕ.zero = gives (computed refl)
  halvesP (ℕ.suc ℕ.zero) = gives (computed refl)
  halvesP (ℕ.suc (ℕ.suc n)) = gives $ step refl $ step refl $ step refl $
    pairᵉ quoteᵉ (invoke refl refl (halvesP n))

-- ω·2 with 2n for n and 2n + 1 for ω + n.
splitOrder : ∀ c d → does (Two.split c Two.<? Two.split d) ≡
  by (parity c) (by (parity d) (does (c <? d)) true) (by (parity d) false (does (c <? d)))
splitOrder c d rewrite parted c | parted d with parity c in pc | parity d in pd
... | zero | zero = does-bit _ _ (sym (bitHalf c d (trans pc (sym pd))))
... | zero | suc zero = refl
... | suc zero | zero = refl
... | suc zero | suc zero = does-bit _ _ (sym (bitHalf c d (trans pc (sym pd))))

private
  orderAt : ∀ c d pc pd → parity c ≡ pc → parity d ≡ pd →
    does (Two.split c Two.<? Two.split d) ≡ by pc (by pd (does (c <? d)) true) (by pd false (does (c <? d)))
  orderAt c d pc pd eqc eqd =
    trans (splitOrder c d) (cong₂ (λ a b → by a (by b (does (c <? d)) true) (by b false (does (c <? d)))) eqc eqd)

opaque
  lt₂P : Tree
  lt₂P = program
    (split (V "arg") "c" "d"
      (bind "ec" (K evener ⋆ (K evener ⊗ V "c"))
        (bind "ed" (K evener ⋆ (K evener ⊗ V "d"))
          (same (V "ec") (V "ed") (K comparer ⋆ (K comparer ⊗ (V "c" ⊗ V "d"))) (V "ec"))))
      (K Nil))

  ordered₂ : ∀ c d → Gives lt₂P (numeral c ∙ numeral d) (truth (does (Two.split c Two.<? Two.split d)))
  ordered₂ c d with even c in ec | evens c | even d in ed | evens d
  ... | true | gc | true | gd =
    subst (λ b → Gives lt₂P (numeral c ∙ numeral d) (truth b))
      (sym (orderAt c d zero zero (evenZero c ec) (evenZero d ed))) $
    gives $ step refl $ letᵉ (invoke refl refl gc) $ letᵉ (invoke refl refl gd) $
      sameᵉ (computed refl) (computed refl) (invoke refl refl (compares c d))
  ... | true | gc | false | gd =
    subst (λ b → Gives lt₂P (numeral c ∙ numeral d) (truth b))
      (sym (orderAt c d zero (suc zero) (evenZero c ec) (oddOne d ed))) $
    gives $ step refl $ letᵉ (invoke refl refl gc) $ letᵉ (invoke refl refl gd) $
      otherᵉ (computed refl) (computed refl) (λ ()) (computed refl)
  ... | false | gc | true | gd =
    subst (λ b → Gives lt₂P (numeral c ∙ numeral d) (truth b))
      (sym (orderAt c d (suc zero) zero (oddOne c ec) (evenZero d ed))) $
    gives $ step refl $ letᵉ (invoke refl refl gc) $ letᵉ (invoke refl refl gd) $
      otherᵉ (computed refl) (computed refl) (λ ()) (computed refl)
  ... | false | gc | false | gd =
    subst (λ b → Gives lt₂P (numeral c ∙ numeral d) (truth b))
      (sym (orderAt c d (suc zero) (suc zero) (oddOne c ec) (oddOne d ed))) $
    gives $ step refl $ letᵉ (invoke refl refl gc) $ letᵉ (invoke refl refl gd) $
      sameᵉ (computed refl) (computed refl) (invoke refl refl (compares c d))

slotTable : ∀ c → toℕ (Two.slot (Two.split c)) ≡
  by (parity c) (toℕ (parity (half c))) (2 ℕ.+ toℕ (parity (half c)))
slotTable c rewrite parted c with parity c
... | zero = lowerSlot (half c)
... | suc zero = upperSlot (half c)

private
  slotAt : ∀ c pc ph → parity c ≡ pc → parity (half c) ≡ ph →
    toℕ (Two.slot (Two.split c)) ≡ by pc (toℕ ph) (2 ℕ.+ toℕ ph)
  slotAt c pc ph eqc eqh =
    trans (slotTable c) (cong₂ (λ a b → by a (toℕ b) (2 ℕ.+ toℕ b)) eqc eqh)

opaque
  sl₂P : Tree
  sl₂P = program
    (bind "h" (K halverP ⋆ (K halverP ⊗ V "arg"))
      (bind "eh" (K evener ⋆ (K evener ⊗ V "h"))
        (bind "ec" (K evener ⋆ (K evener ⊗ V "arg"))
          (same (V "ec") (K (atom "True"))
            (same (V "eh") (K (atom "True")) (K (numeral 0)) (K (numeral 1)))
            (same (V "eh") (K (atom "True")) (K (numeral 2)) (K (numeral 3)))))))

  slotted₂ : ∀ c → Gives sl₂P (numeral c) (numeral (toℕ (Two.slot (Two.split c))))
  slotted₂ c with even c in ec | evens c | even (half c) in eh | evens (half c)
  ... | true | gc | true | gh = subst (λ k → Gives sl₂P (numeral c) (numeral k))
      (sym (slotAt c zero zero (evenZero c ec) (evenZero (half c) eh))) $
    gives $ letᵉ (invoke refl refl (halvesP c)) $ letᵉ (invoke refl refl gh) $
      letᵉ (invoke refl refl gc) $ sameᵉ (computed refl) quoteᵉ $ sameᵉ (computed refl) quoteᵉ quoteᵉ
  ... | true | gc | false | gh = subst (λ k → Gives sl₂P (numeral c) (numeral k))
      (sym (slotAt c zero (suc zero) (evenZero c ec) (oddOne (half c) eh))) $
    gives $ letᵉ (invoke refl refl (halvesP c)) $ letᵉ (invoke refl refl gh) $
      letᵉ (invoke refl refl gc) $ sameᵉ (computed refl) quoteᵉ $ otherᵉ (computed refl) quoteᵉ (λ ()) quoteᵉ
  ... | false | gc | true | gh = subst (λ k → Gives sl₂P (numeral c) (numeral k))
      (sym (slotAt c (suc zero) zero (oddOne c ec) (evenZero (half c) eh))) $
    gives $ letᵉ (invoke refl refl (halvesP c)) $ letᵉ (invoke refl refl gh) $
      letᵉ (invoke refl refl gc) $ otherᵉ (computed refl) quoteᵉ (λ ()) $ sameᵉ (computed refl) quoteᵉ quoteᵉ
  ... | false | gc | false | gh = subst (λ k → Gives sl₂P (numeral c) (numeral k))
      (sym (slotAt c (suc zero) (suc zero) (oddOne c ec) (oddOne (half c) eh))) $
    gives $ letᵉ (invoke refl refl (halvesP c)) $ letᵉ (invoke refl refl gh) $
      letᵉ (invoke refl refl gc) $ otherᵉ (computed refl) quoteᵉ (λ ()) $
        otherᵉ (computed refl) quoteᵉ (λ ()) quoteᵉ

-- ω² with the diagonal enumeration of pairs.
private
  sqTrue : ∀ i n j m → i < j → does ((i , n) Sq.<? (j , m)) ≡ true
  sqTrue i n j m lt = does-bit ((i , n) Sq.<? (j , m)) (yes lt) (sqLess i n j m lt)

  sqFalse : ∀ i n j m → j < i → does ((i , n) Sq.<? (j , m)) ≡ false
  sqFalse i n j m gt = does-bit ((i , n) Sq.<? (j , m)) (no (λ lt → <-asym lt gt)) (sqMore i n j m gt)

  sqEqual : ∀ i n m → does ((i , n) Sq.<? (i , m)) ≡ does (n <? m)
  sqEqual i n m = does-bit _ _ (sqSame i n m)

opaque
  ltSqP : Tree
  ltSqP = program
    (split (V "arg") "c" "d"
      (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c"))
        (bind "v" (K unpairer ⋆ (K unpairer ⊗ V "d"))
          (split (V "u") "i" "n"
            (split (V "v") "j" "m"
              (same (K comparer ⋆ (K comparer ⊗ (V "i" ⊗ V "j"))) (K (atom "True")) (K (atom "True"))
                (same (K comparer ⋆ (K comparer ⊗ (V "j" ⊗ V "i"))) (K (atom "True")) (K (atom "False"))
                  (K comparer ⋆ (K comparer ⊗ (V "n" ⊗ V "m")))))
              (K Nil))
            (K Nil))))
      (K Nil))

  coreSq : ∀ c d i n j m →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
    (d1 : Dec (i < j)) (d2 : Dec (j < i)) →
    Gives comparer (comparer ∙ numeral i ∙ numeral j) (truth (does d1)) →
    Gives comparer (comparer ∙ numeral j ∙ numeral i) (truth (does d2)) →
    Gives ltSqP (numeral c ∙ numeral d) (truth (does ((i , n) Sq.<? (j , m))))
  coreSq c d i n j m uc ud (yes lt) _ g1 g2 =
    subst (λ b → Gives ltSqP (numeral c ∙ numeral d) (truth b)) (sym (sqTrue i n j m lt)) $
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ sameᵉ (invoke refl refl g1) quoteᵉ quoteᵉ
  coreSq c d i n j m uc ud (no _) (yes gt) g1 g2 =
    subst (λ b → Gives ltSqP (numeral c ∙ numeral d) (truth b)) (sym (sqFalse i n j m gt)) $
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ otherᵉ (invoke refl refl g1) quoteᵉ (λ ()) $
        sameᵉ (invoke refl refl g2) quoteᵉ quoteᵉ
  coreSq c d i n j m uc ud (no ¬lt) (no ¬gt) g1 g2 with <-cmp i j
  ... | tri< lt _ _ = ⊥-elim (¬lt lt)
  ... | tri> _ _ gt = ⊥-elim (¬gt gt)
  ... | tri≈ _ refl _ =
    subst (λ b → Gives ltSqP (numeral c ∙ numeral d) (truth b)) (sym (sqEqual i n m)) $
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ otherᵉ (invoke refl refl g1) quoteᵉ (λ ()) $
        otherᵉ (invoke refl refl g2) quoteᵉ (λ ()) $ invoke refl refl (compares n m)

orderedSq : ∀ c d → Gives ltSqP (numeral c ∙ numeral d) (truth (does (diagonal c Sq.<? diagonal d)))
orderedSq c d = coreSq c d i n j m (unpairs c) (unpairs d) (i <? j) (j <? i) (compares i j) (compares j i)
  where
    i = proj₁ (diagonal c)
    n = proj₂ (diagonal c)
    j = proj₁ (diagonal d)
    m = proj₂ (diagonal d)

private
  colourAt : ∀ n p → parity n ≡ p → toℕ (n mod 2) ≡ toℕ p
  colourAt n p eq = cong toℕ (trans (parities n) eq)

opaque
  slSqP : Tree
  slSqP = program
    (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "arg"))
      (split (V "u") "i" "n"
        (same (K evener ⋆ (K evener ⊗ V "n")) (K (atom "True")) (K (numeral 0)) (K (numeral 1)))
        (K Nil)))

  slottedSq : ∀ c → Gives slSqP (numeral c) (numeral (toℕ (Sq.slot (diagonal c))))
  slottedSq c with even (proj₂ (diagonal c)) in en | evens (proj₂ (diagonal c))
  ... | true | g = subst (λ k → Gives slSqP (numeral c) (numeral k))
      (sym (colourAt (proj₂ (diagonal c)) zero (evenZero (proj₂ (diagonal c)) en))) $
    gives $ letᵉ (invoke refl refl (unpairs c)) $ step refl $ sameᵉ (invoke refl refl g) quoteᵉ quoteᵉ
  ... | false | g = subst (λ k → Gives slSqP (numeral c) (numeral k))
      (sym (colourAt (proj₂ (diagonal c)) (suc zero) (oddOne (proj₂ (diagonal c)) en))) $
    gives $ letᵉ (invoke refl refl (unpairs c)) $ step refl $ otherᵉ (invoke refl refl g) quoteᵉ (λ ()) quoteᵉ

private
  opaque
    unfolding halverP lt₂P sl₂P ltSqP slSqP comparer evener unpairer

    small-lt₂ : Small lt₂P
    small-lt₂ = toWitness {a? = small? lt₂P} _

    small-sl₂ : Small sl₂P
    small-sl₂ = toWitness {a? = small? sl₂P} _

    small-ltSq : Small ltSqP
    small-ltSq = toWitness {a? = small? ltSqP} _

    small-slSq : Small slSqP
    small-slSq = toWitness {a? = small? slSqP} _

computed₂ : Computed Two.omega·2 Two.slot
computed₂ = record
  { point = Two.split
  ; decodes = λ _ → refl
  ; lt = lt₂P
  ; sl = sl₂P
  ; small-lt = small-lt₂
  ; small-sl = small-sl₂
  ; ordered = ordered₂
  ; slotted = slotted₂
  }

-- The classes of Classes at ω·2, one interleaved index test, for PX programs.
module AtTwo = Classes Two.omega·2 Two.normal computed₂

computedSq : Computed Sq.omega² Sq.slot
computedSq = record
  { point = diagonal
  ; decodes = λ _ → refl
  ; lt = ltSqP
  ; sl = slSqP
  ; small-lt = small-ltSq
  ; small-sl = small-slSq
  ; ordered = orderedSq
  ; slotted = slottedSq
  }

-- The classes of Classes at ω², for PX programs.
module AtSquare = Classes Sq.omega² Sq.normal computedSq
