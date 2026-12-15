{-# OPTIONS --safe #-}

-- PX programs for the power blocks of EpsilonExponents, given PX programs for
-- the exponents: a representation of exponents as PX values, a program that
-- decodes a code to an exponent and one that decides the order of two. A
-- limit part is held as the list of its exponents. Programs that apply
-- themselves to themselves decode a code to its list with the code as fuel,
-- check that a list does not increase and that its exponents lie in (0, a),
-- and compare two lists lexicographically; each gives on every input the
-- value of a Boolean function proved to be the decision it stands for. The
-- comparison of two ranks of the block of ω^a is a closure over a, and their
-- slot is the parity of the finite part.
open import Shared.Difference.Levels.EpsilonExponents using (Exponents; module Over)

module Shared.Difference.Levels.EpsilonExponentsPX (Es : Exponents) where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat as ℕ using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes using (Small; small?)
open import Shared.Difference.Omega.PX.Stages using (comparer; compares; unpairer; unpairs; truth)
open import Shared.Difference.Levels.EpsilonTerms using (reflects; false≢true)

open Exponents Es using (X; _≺_; _≺?_; nought; decode)
open Over Es using
  (_≟_; _≼_; _<ᴸ_; nil<; head<; tail<; _≟ᴸ_; _<ᴸ?_; first; Sorted; cons; sorted?; Below; below?; dec;
   noughtFirst; module Block)
module S = Over Es

-- Boolean connectives as programs compute them.
orᵇ andᵇ : Bool → Bool → Bool
orᵇ x y = if x then true else y
andᵇ x y = if x then y else false

orᴾ andᴾ eqᴾ : Px → Px → Px
orᴾ x y = same x (K (atom "True")) (K (atom "True")) y
andᴾ x y = same x (K (atom "True")) y (K (atom "False"))
eqᴾ x y = same x y (K (atom "True")) (K (atom "False"))

orᵉ : ∀ {r x y} p {q} → r ⊢ x ⇓ truth p → r ⊢ y ⇓ truth q →
  r ⊢ CEq x (CQuote (atom "True")) (CQuote (atom "True")) y ⇓ truth (orᵇ p q)
orᵉ true gx gy = sameᵉ gx quoteᵉ quoteᵉ
orᵉ false gx gy = otherᵉ gx quoteᵉ (λ ()) gy

andᵉ : ∀ {r x y} p {q} → r ⊢ x ⇓ truth p → r ⊢ y ⇓ truth q →
  r ⊢ CEq x (CQuote (atom "True")) y (CQuote (atom "False")) ⇓ truth (andᵇ p q)
andᵉ true gx gy = sameᵉ gx quoteᵉ gy
andᵉ false gx gy = otherᵉ gx quoteᵉ (λ ()) quoteᵉ

-- Equality of values that represent members of a type with decidable equality.
eqᵉ : ∀ {A : Set} (rep : A → Tree) → (∀ {x y} → rep x ≡ rep y → x ≡ y) → (eq? : ∀ x y → Dec (x ≡ y)) →
  ∀ {r p q} x y → r ⊢ p ⇓ rep x → r ⊢ q ⇓ rep y →
  r ⊢ CEq p q (CQuote (atom "True")) (CQuote (atom "False")) ⇓ truth (does (eq? x y))
eqᵉ rep inj eq? x y gx gy with eq? x y
... | yes refl = sameᵉ gx gy quoteᵉ
... | no differ = otherᵉ gx gy (λ e → differ (inj e)) quoteᵉ

-- The decisions on lists of exponents as Boolean functions.
lessLᵇ : List X → List X → Bool
lessLᵇ _ [] = false
lessLᵇ [] (_ ∷ _) = true
lessLᵇ (x ∷ l) (y ∷ m) = orᵇ (does (x ≺? y)) (andᵇ (does (x ≟ y)) (lessLᵇ l m))

lessL-to : ∀ l m → lessLᵇ l m ≡ true → l <ᴸ m
lessL-to [] (y ∷ m) _ = nil<
lessL-to (x ∷ l) (y ∷ m) h with x ≺? y
... | yes p = head< p
... | no _ with x ≟ y
...   | yes refl = tail< (lessL-to l m h)
...   | no _ = ⊥-elim (false≢true h)

lessL-from : ∀ {l m} → l <ᴸ m → lessLᵇ l m ≡ true
lessL-from nil< = refl
lessL-from (head< {x} {y} p) with x ≺? y
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p p)
lessL-from (tail< {x} p) with x ≺? x
... | yes _ = refl
... | no _ with x ≟ x
...   | yes _ = lessL-from p
...   | no ne = ⊥-elim (ne refl)

sortedᵇ : List X → Bool
sortedᵇ [] = true
sortedᵇ (x ∷ []) = true
sortedᵇ (x ∷ y ∷ l) = andᵇ (sortedᵇ (y ∷ l)) (orᵇ (does (y ≺? x)) (does (y ≟ x)))

sorted-to : ∀ l → sortedᵇ l ≡ true → Sorted l
sorted-to [] _ = Sorted.[]
sorted-to (x ∷ []) _ = cons Sorted.[] (noughtFirst x)
sorted-to (x ∷ y ∷ l) = next (sorted-to (y ∷ l))
  where
    next : (sortedᵇ (y ∷ l) ≡ true → Sorted (y ∷ l)) → sortedᵇ (x ∷ y ∷ l) ≡ true → Sorted (x ∷ y ∷ l)
    next rec h with sortedᵇ (y ∷ l)
    ... | false = ⊥-elim (false≢true h)
    ... | true with y ≺? x
    ...   | yes p = cons (rec refl) (inj₁ p)
    ...   | no _ with y ≟ x
    ...     | yes eq = cons (rec refl) (inj₂ eq)
    ...     | no _ = ⊥-elim (false≢true h)

sorted-from : ∀ {l} → Sorted l → sortedᵇ l ≡ true
sorted-from Sorted.[] = refl
sorted-from (cons Sorted.[] _) = refl
sorted-from (cons {x} (cons {y} s p) le) rewrite sorted-from (cons s p) = leads le
  where
    leads : y ≼ x → orᵇ (does (y ≺? x)) (does (y ≟ x)) ≡ true
    leads le with y ≺? x
    ... | yes _ = refl
    ... | no ¬p with y ≟ x | le
    ...   | yes _ | _ = refl
    ...   | no _ | inj₁ q = ⊥-elim (¬p q)
    ...   | no ne | inj₂ eq = ⊥-elim (ne eq)

belowᵇ : X → List X → Bool
belowᵇ a [] = true
belowᵇ a (e ∷ l) = andᵇ (does (nought ≺? e)) (andᵇ (does (e ≺? a)) (belowᵇ a l))

below-to : ∀ a l → belowᵇ a l ≡ true → Below a l
below-to a [] _ = Below.[]
below-to a (e ∷ l) h with nought ≺? e | e ≺? a
... | yes p | yes q = (p , q) Below.∷ below-to a l h
... | yes _ | no _ = ⊥-elim (false≢true h)
... | no _ | _ = ⊥-elim (false≢true h)

below-from : ∀ {a l} → Below a l → belowᵇ a l ≡ true
below-from Below.[] = refl
below-from {a} (Below._∷_ {e} (p , q) r) with nought ≺? e | e ≺? a
... | yes _ | yes _ = below-from r
... | no ¬p | _ = ⊥-elim (¬p p)
... | yes _ | no ¬q = ⊥-elim (¬q q)

-- The limit part a check keeps.
checkᴸ : X → List X → List X
checkᴸ a l = if sortedᵇ l then (if belowᵇ a l then l else []) else []

checks : ∀ a l → proj₁ (Block.check a l) ≡ checkᴸ a l
checks a l
  rewrite reflects (sortedᵇ l) (sorted? l) (sorted-to l) sorted-from
        | reflects (belowᵇ a l) (S.below? a l) (below-to a l) below-from
  with sorted? l | S.below? a l
... | yes _ | yes _ = refl
... | yes _ | no _ = refl
... | no _ | yes _ = refl
... | no _ | no _ = refl

blockᵇ : List X → ℕ → List X → ℕ → Bool
blockᵇ x n y m = orᵇ (lessLᵇ x y) (andᵇ (does (x ≟ᴸ y)) (does (n ℕ.<? m)))

module Ranks (a : X) where
  open Block a using (Lim; _⊏_; _⊏?_; decodeB)

  private
    holds : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
    holds (yes p) _ = p
    holds (no _) h = ⊥-elim (false≢true h)

    decided : ∀ {P : Set} (d : Dec P) → P → does d ≡ true
    decided (yes _) _ = refl
    decided (no ¬p) p = ⊥-elim (¬p p)

  ordered : ∀ (x y : Lim) n m → blockᵇ (proj₁ x) n (proj₁ y) m ≡ does ((x , n) ⊏? (y , m))
  ordered x y n m = reflects _ ((x , n) ⊏? (y , m)) to from
    where
      to : blockᵇ (proj₁ x) n (proj₁ y) m ≡ true → (x , n) ⊏ (y , m)
      to h with lessLᵇ (proj₁ x) (proj₁ y) in eq
      ... | true = inj₁ (lessL-to _ _ eq)
      ... | false with proj₁ x ≟ᴸ proj₁ y
      ...   | yes e = inj₂ (e , holds (n ℕ.<? m) h)
      ...   | no _ = ⊥-elim (false≢true h)

      from : (x , n) ⊏ (y , m) → blockᵇ (proj₁ x) n (proj₁ y) m ≡ true
      from (inj₁ p) rewrite lessL-from p = refl
      from (inj₂ (e , q)) with lessLᵇ (proj₁ x) (proj₁ y)
      ... | true = refl
      ... | false with proj₁ x ≟ᴸ proj₁ y
      ...   | yes _ = decided (n ℕ.<? m) q
      ...   | no differ = ⊥-elim (differ e)

  limitOf : ℕ → List X
  limitOf c = checkᴸ a (dec (ℕ.suc (proj₁ (diagonal c))) (proj₁ (diagonal c)))

  orders : ∀ c d →
    blockᵇ (limitOf c) (proj₂ (diagonal c)) (limitOf d) (proj₂ (diagonal d)) ≡ does (decodeB c ⊏? decodeB d)
  orders c d = trans (cong₂ (λ x y → blockᵇ x (proj₂ (diagonal c)) y (proj₂ (diagonal d)))
    (sym (checks a (dec (ℕ.suc (proj₁ (diagonal c))) (proj₁ (diagonal c)))))
    (sym (checks a (dec (ℕ.suc (proj₁ (diagonal d))) (proj₁ (diagonal d))))))
    (ordered (proj₁ (decodeB c)) (proj₁ (decodeB d)) _ _)

-- Programs for the exponents.
record Coded : Set where
  field
    rep : X → Tree
    rep-injective : ∀ {x y} → rep x ≡ rep y → x ≡ y
    rep-small : ∀ x → Small (rep x)
    decoderX lessX : Tree
    decoderX-small : Small decoderX
    lessX-small : Small lessX
    decodesX : ∀ c → Gives decoderX (numeral c) (rep (decode c))
    lessesX : ∀ x y → Gives lessX (rep x ∙ rep y) (truth (does (x ≺? y)))

module Programs (Cd : Coded) where
  open Coded Cd

  listT : List X → Tree
  listT [] = Nil
  listT (x ∷ l) = rep x ∙ listT l

  private
    leftOf rightOf : Tree → Tree
    leftOf (x ∙ _) = x
    leftOf t = t
    rightOf (_ ∙ y) = y
    rightOf t = t

  listT-injective : ∀ {l m} → listT l ≡ listT m → l ≡ m
  listT-injective {[]} {[]} _ = refl
  listT-injective {[]} {_ ∷ _} ()
  listT-injective {_ ∷ _} {[]} ()
  listT-injective {x ∷ l} {y ∷ m} eq =
    cong₂ _∷_ (rep-injective (cong leftOf eq)) (listT-injective (cong rightOf eq))

  -- The list of a code, with fuel.
  decLBody : Px
  decLBody =
    split (V "arg") "self" "fc"
      (split (V "fc") "f" "c"
        (split (V "f") "_" "g"
          (split (V "c") "_" "c′"
            (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c′"))
              (split (V "u") "i" "j" ((V "dx" ⋆ V "i") ⊗ (V "self" ⋆ (V "self" ⊗ (V "g" ⊗ V "j")))) (K Nil)))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil)

  opaque
    decLCode : Tree
    decLCode = compile ("arg" ∷ "dx" ∷ []) decLBody

  decL : Tree
  decL = Clo (decoderX ∙ Nil) decLCode

  opaque
    unfolding decLCode

    decLs : ∀ f c → Gives decL (decL ∙ numeral f ∙ numeral c) (listT (dec f c))
    decLs ℕ.zero c = gives (computed refl)
    decLs (ℕ.suc f) ℕ.zero = gives (computed refl)
    decLs (ℕ.suc f) (ℕ.suc c) = gives $ step refl $ step refl $ step refl $ step refl $
      letᵉ (invoke refl refl (unpairs c)) $ step refl $
        pairᵉ (invoke refl refl (decodesX (proj₁ (diagonal c)))) (invoke refl refl (decLs f (proj₂ (diagonal c))))

  -- Lexicographic order of lists.
  lexLBody : Px
  lexLBody =
    split (V "arg") "self" "lm"
      (split (V "lm") "l" "m"
        (split (V "m") "y" "m′"
          (split (V "l") "x" "l′"
            (orᴾ (V "lt" ⋆ (V "x" ⊗ V "y"))
              (andᴾ (eqᴾ (V "x") (V "y")) (V "self" ⋆ (V "self" ⊗ (V "l′" ⊗ V "m′")))))
            (K (atom "True")))
          (K (atom "False")))
        (K Nil))
      (K Nil)

  opaque
    lexLCode : Tree
    lexLCode = compile ("arg" ∷ "lt" ∷ []) lexLBody

  lexL : Tree
  lexL = Clo (lessX ∙ Nil) lexLCode

  opaque
    unfolding lexLCode

    lexLs : ∀ l m → Gives lexL (lexL ∙ listT l ∙ listT m) (truth (lessLᵇ l m))
    lexLs [] [] = gives (computed refl)
    lexLs (_ ∷ _) [] = gives (computed refl)
    lexLs [] (_ ∷ _) = gives (computed refl)
    lexLs (x ∷ l) (y ∷ m) = gives $ step refl $ step refl $ step refl $ step refl $
      orᵉ _ (invoke refl refl (lessesX x y))
        (andᵉ _ (eqᵉ rep rep-injective _≟_ x y (computed refl) (computed refl)) (invoke refl refl (lexLs l m)))

  -- Lists that do not increase.
  sortLBody : Px
  sortLBody =
    split (V "arg") "self" "l"
      (split (V "l") "x" "r"
        (split (V "r") "y" "_"
          (andᴾ (V "self" ⋆ (V "self" ⊗ V "r")) (orᴾ (V "lt" ⋆ (V "y" ⊗ V "x")) (eqᴾ (V "y") (V "x"))))
          (K (atom "True")))
        (K (atom "True")))
      (K Nil)

  opaque
    sortLCode : Tree
    sortLCode = compile ("arg" ∷ "lt" ∷ []) sortLBody

  sortL : Tree
  sortL = Clo (lessX ∙ Nil) sortLCode

  opaque
    unfolding sortLCode

    sortLs : ∀ l → Gives sortL (sortL ∙ listT l) (truth (sortedᵇ l))
    sortLs [] = gives (computed refl)
    sortLs (x ∷ []) = gives (computed refl)
    sortLs (x ∷ y ∷ l) = gives $ step refl $ step refl $ step refl $
      andᵉ _ (invoke refl refl (sortLs (y ∷ l)))
        (orᵉ _ (invoke refl refl (lessesX y x)) (eqᵉ rep rep-injective _≟_ y x (computed refl) (computed refl)))

  -- Exponents in (0, a).
  belowLBody : Px
  belowLBody =
    split (V "arg") "self" "al"
      (split (V "al") "a" "l"
        (split (V "l") "e" "r"
          (andᴾ (V "lt" ⋆ (V "z" ⊗ V "e"))
            (andᴾ (V "lt" ⋆ (V "e" ⊗ V "a")) (V "self" ⋆ (V "self" ⊗ (V "a" ⊗ V "r")))))
          (K (atom "True")))
        (K Nil))
      (K Nil)

  opaque
    belowLCode : Tree
    belowLCode = compile ("arg" ∷ "lt" ∷ "z" ∷ []) belowLBody

  belowL : Tree
  belowL = Clo (lessX ∙ rep nought ∙ Nil) belowLCode

  opaque
    unfolding belowLCode

    belowLs : ∀ a l → Gives belowL (belowL ∙ rep a ∙ listT l) (truth (belowᵇ a l))
    belowLs a [] = gives (computed refl)
    belowLs a (e ∷ l) = gives $ step refl $ step refl $ step refl $
      andᵉ _ (invoke refl refl (lessesX nought e))
        (andᵉ _ (invoke refl refl (lessesX e a)) (invoke refl refl (belowLs a l)))

  -- The limit part of a code i in the block of ω^a.
  limitLBody : Px
  limitLBody =
    split (V "arg") "a" "i"
      (bind "t" (V "dl" ⋆ (V "dl" ⊗ ((K (atom "S") ⊗ V "i") ⊗ V "i")))
        (same (V "sl" ⋆ (V "sl" ⊗ V "t")) (K (atom "True"))
          (same (V "bl" ⋆ (V "bl" ⊗ (V "a" ⊗ V "t"))) (K (atom "True")) (V "t") (K Nil))
          (K Nil)))
      (K Nil)

  opaque
    limitLCode : Tree
    limitLCode = compile ("arg" ∷ "dl" ∷ "sl" ∷ "bl" ∷ []) limitLBody

  limitL : Tree
  limitL = Clo (decL ∙ sortL ∙ belowL ∙ Nil) limitLCode

  opaque
    unfolding limitLCode

    limitReading : ∀ a i t (st bt : Bool) →
      Gives decL (decL ∙ numeral (ℕ.suc i) ∙ numeral i) (listT t) →
      Gives sortL (sortL ∙ listT t) (truth st) →
      Gives belowL (belowL ∙ rep a ∙ listT t) (truth bt) →
      Gives limitL (rep a ∙ numeral i) (listT (if st then (if bt then t else []) else []))
    limitReading a i t false bt gd gs gb = gives $ step refl $ letᵉ (invoke refl refl gd) $
      otherᵉ (invoke refl refl gs) quoteᵉ (λ ()) quoteᵉ
    limitReading a i t true false gd gs gb = gives $ step refl $ letᵉ (invoke refl refl gd) $
      sameᵉ (invoke refl refl gs) quoteᵉ $ otherᵉ (invoke refl refl gb) quoteᵉ (λ ()) quoteᵉ
    limitReading a i t true true gd gs gb = gives $ step refl $ letᵉ (invoke refl refl gd) $
      sameᵉ (invoke refl refl gs) quoteᵉ $ sameᵉ (invoke refl refl gb) quoteᵉ (computed refl)

  limitLs : ∀ a i → Gives limitL (rep a ∙ numeral i) (listT (checkᴸ a (dec (ℕ.suc i) i)))
  limitLs a i = limitReading a i t (sortedᵇ t) (belowᵇ a t) (decLs (ℕ.suc i) i) (sortLs t) (belowLs a t)
    where t = dec (ℕ.suc i) i

  -- The order of two ranks of the block of ω^a.
  blockBody : Px
  blockBody =
    split (V "arg") "c" "d"
      (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c"))
        (bind "v" (K unpairer ⋆ (K unpairer ⊗ V "d"))
          (split (V "u") "i" "n"
            (split (V "v") "j" "m"
              (bind "x" (V "ll" ⋆ (V "a" ⊗ V "i"))
                (bind "y" (V "ll" ⋆ (V "a" ⊗ V "j"))
                  (orᴾ (V "lx" ⋆ (V "lx" ⊗ (V "x" ⊗ V "y")))
                    (andᴾ (eqᴾ (V "x") (V "y")) (K comparer ⋆ (K comparer ⊗ (V "n" ⊗ V "m")))))))
              (K Nil))
            (K Nil))))
      (K Nil)

  opaque
    blockCode : Tree
    blockCode = compile ("arg" ∷ "a" ∷ "ll" ∷ "lx" ∷ []) blockBody

  blockP : X → Tree
  blockP a = Clo (rep a ∙ limitL ∙ lexL ∙ Nil) blockCode

  opaque
    unfolding blockCode

    coreBlock : ∀ a c d i n j m x y →
      Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
      Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
      Gives limitL (rep a ∙ numeral i) (listT x) →
      Gives limitL (rep a ∙ numeral j) (listT y) →
      Gives (blockP a) (numeral c ∙ numeral d) (truth (blockᵇ x n y m))
    coreBlock a c d i n j m x y uc ud gx gy =
      gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
        step refl $ step refl $ letᵉ (invoke refl refl gx) $ letᵉ (invoke refl refl gy) $
          orᵉ _ (invoke refl refl (lexLs x y))
            (andᵉ _ (eqᵉ listT listT-injective _≟ᴸ_ x y (computed refl) (computed refl))
              (invoke refl refl (compares n m)))

  blockG : ∀ a c d → Gives (blockP a) (numeral c ∙ numeral d)
    (truth (does (Block._⊏?_ a (Block.decodeB a c) (Block.decodeB a d))))
  blockG a c d = subst (λ b → Gives (blockP a) (numeral c ∙ numeral d) (truth b)) (Ranks.orders a c d)
    (coreBlock a c d i n j m (Ranks.limitOf a c) (Ranks.limitOf a d) (unpairs c) (unpairs d)
      (limitLs a i) (limitLs a j))
    where
      i = proj₁ (diagonal c)
      n = proj₂ (diagonal c)
      j = proj₁ (diagonal d)
      m = proj₂ (diagonal d)

  -- Every atom of the programs is in the stock.
  private
    opaque
      unfolding decLCode lexLCode sortLCode belowLCode limitLCode blockCode comparer unpairer

      small-decL : Small decL
      small-decL = _ , (decoderX-small , _) , toWitness {a? = small? decLCode} _ , _

      small-lexL : Small lexL
      small-lexL = _ , (lessX-small , _) , toWitness {a? = small? lexLCode} _ , _

      small-sortL : Small sortL
      small-sortL = _ , (lessX-small , _) , toWitness {a? = small? sortLCode} _ , _

      small-belowL : Small belowL
      small-belowL = _ , (lessX-small , rep-small nought , _) , toWitness {a? = small? belowLCode} _ , _

      small-limitL : Small limitL
      small-limitL = _ , (small-decL , small-sortL , small-belowL , _) , toWitness {a? = small? limitLCode} _ , _

      small-blockP′ : ∀ a → Small (blockP a)
      small-blockP′ a = _ , (rep-small a , small-limitL , small-lexL , _) , toWitness {a? = small? blockCode} _ , _

  small-blockP : ∀ a → Small (blockP a)
  small-blockP = small-blockP′
