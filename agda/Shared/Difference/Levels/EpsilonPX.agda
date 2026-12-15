{-# OPTIONS --safe #-}

-- PX programs that compare codes and give slots at every ordinal 0 < α < ε₀
-- in its Cantor presentation (Epsilon). A term is held as a PX value, 𝟎 as
-- Nil and ω^a + b as the pair of a and b. Programs that apply themselves to
-- themselves decode a code to its term with the code as fuel, check that a
-- term is normal with its exponents in [1, a), and compare two terms; each
-- gives on every input the value of its counterpart in EpsilonTerms. Along
-- the stack the programs are closures over those of the blocks, with the
-- bodies of CantorPX. So at every level below ε₀ the classes of Classes are
-- related as at ω for PX programs, with no hypothesis.
module Shared.Difference.Levels.EpsilonPX where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.Nat as ℕ using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst)
open import Relation.Nullary using (yes; no; does)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Ordinals.Cantor using (Cnf; 𝟎; ω^_+_; Normal; O; ⟨_∣_⟩)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes using (Small; small?)
open import Shared.Difference.Omega.PX.Stages using (comparer; compares; unpairer; unpairs; evener; truth)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.Classes numbering using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Levels.Classes numbering using () renaming (module At to Level)
open import Shared.Difference.Levels.PXSwitching using (Computed; module Classes)
open import Shared.Difference.Levels.CantorPX using
  (falseP; falseG; zeroP; zeroG; idP; colourP; colourG; finalCode; colourCode; cmpCode; slotsCode)
open import Shared.Difference.Levels.CnfBlock using (_≟ᶜ_; dec; module Block)
open import Shared.Difference.Levels.EpsilonTerms
open import Shared.Difference.Levels.Epsilon

-- Terms as PX values.
term : Cnf → Tree
term 𝟎 = Nil
term (ω^ a + b) = term a ∙ term b

private
  leftOf rightOf : Tree → Tree
  leftOf (x ∙ _) = x
  leftOf t = t
  rightOf (_ ∙ y) = y
  rightOf t = t

term-injective : ∀ {x y} → term x ≡ term y → x ≡ y
term-injective {𝟎} {𝟎} _ = refl
term-injective {𝟎} {ω^ _ + _} ()
term-injective {ω^ _ + _} {𝟎} ()
term-injective {ω^ a + b} {ω^ c + d} eq =
  cong₂ ω^_+_ (term-injective (cong leftOf eq)) (term-injective (cong rightOf eq))

-- The order of terms.
opaque
  termComparer : Tree
  termComparer = program
    (split (V "arg") "self" "xy"
      (split (V "xy") "x" "y"
        (split (V "y") "c" "d"
          (split (V "x") "a" "b"
            (same (V "self" ⋆ (V "self" ⊗ (V "a" ⊗ V "c"))) (K (atom "True")) (K (atom "True"))
              (same (V "a") (V "c") (V "self" ⋆ (V "self" ⊗ (V "b" ⊗ V "d"))) (K (atom "False"))))
            (K (atom "True")))
          (K (atom "False")))
        (K Nil))
      (K Nil))

  termCompares : ∀ x y → Gives termComparer (termComparer ∙ term x ∙ term y) (truth (lessᵇ x y))
  termCompares 𝟎 𝟎 = gives (computed refl)
  termCompares (ω^ _ + _) 𝟎 = gives (computed refl)
  termCompares 𝟎 (ω^ _ + _) = gives (computed refl)
  termCompares (ω^ a + b) (ω^ c + d) with lessᵇ a c | termCompares a c
  ... | true | g = gives $ step refl $ step refl $ step refl $ step refl $
    sameᵉ (invoke refl refl g) quoteᵉ quoteᵉ
  ... | false | g with a ≟ᶜ c
  ...   | yes refl = gives $ step refl $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl g) quoteᵉ (λ ()) $
      sameᵉ (computed refl) (computed refl) (invoke refl refl (termCompares b d))
  ...   | no differ = gives $ step refl $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl g) quoteᵉ (λ ()) $
      otherᵉ (computed refl) (computed refl) (λ eq → differ (term-injective eq)) quoteᵉ

-- Normality: both parts normal and the leading exponent of the rest at most the first.
opaque
  normalChecker : Tree
  normalChecker = program
    (split (V "arg") "self" "t"
      (split (V "t") "a" "b"
        (same (V "self" ⋆ (V "self" ⊗ V "a")) (K (atom "True"))
          (same (V "self" ⋆ (V "self" ⊗ V "b")) (K (atom "True"))
            (split (V "b") "e" "_"
              (same (K termComparer ⋆ (K termComparer ⊗ (V "e" ⊗ V "a"))) (K (atom "True")) (K (atom "True"))
                (same (V "e") (V "a") (K (atom "True")) (K (atom "False"))))
              (K (atom "True")))
            (K (atom "False")))
          (K (atom "False")))
        (K (atom "True")))
      (K Nil))

  coreNormal : ∀ a b (na nb : Bool) →
    Gives normalChecker (normalChecker ∙ term a) (truth na) →
    Gives normalChecker (normalChecker ∙ term b) (truth nb) →
    Gives normalChecker (normalChecker ∙ term (ω^ a + b))
      (truth (if na then (if nb then leadsᵇ b a else false) else false))
  coreNormal a b false nb ga gb = gives $ step refl $ step refl $
    otherᵉ (invoke refl refl ga) quoteᵉ (λ ()) quoteᵉ
  coreNormal a b true false ga gb = gives $ step refl $ step refl $
    sameᵉ (invoke refl refl ga) quoteᵉ $ otherᵉ (invoke refl refl gb) quoteᵉ (λ ()) quoteᵉ
  coreNormal a 𝟎 true true ga gb = gives $ step refl $ step refl $
    sameᵉ (invoke refl refl ga) quoteᵉ $ sameᵉ (invoke refl refl gb) quoteᵉ $ atomᵉ (computed refl) quoteᵉ
  coreNormal a (ω^ e + f) true true ga gb with lessᵇ e a | termCompares e a
  ... | true | g = gives $ step refl $ step refl $
    sameᵉ (invoke refl refl ga) quoteᵉ $ sameᵉ (invoke refl refl gb) quoteᵉ $ step refl $
      sameᵉ (invoke refl refl g) quoteᵉ quoteᵉ
  ... | false | g with e ≟ᶜ a
  ...   | yes refl = gives $ step refl $ step refl $
    sameᵉ (invoke refl refl ga) quoteᵉ $ sameᵉ (invoke refl refl gb) quoteᵉ $ step refl $
      otherᵉ (invoke refl refl g) quoteᵉ (λ ()) $ sameᵉ (computed refl) (computed refl) quoteᵉ
  ...   | no differ = gives $ step refl $ step refl $
    sameᵉ (invoke refl refl ga) quoteᵉ $ sameᵉ (invoke refl refl gb) quoteᵉ $ step refl $
      otherᵉ (invoke refl refl g) quoteᵉ (λ ()) $
        otherᵉ (computed refl) (computed refl) (λ eq → differ (term-injective eq)) quoteᵉ

  normalChecks : ∀ t → Gives normalChecker (normalChecker ∙ term t) (truth (normalᵇ t))
  normalChecks 𝟎 = gives (computed refl)
  normalChecks (ω^ a + b) = coreNormal a b (normalᵇ a) (normalᵇ b) (normalChecks a) (normalChecks b)

-- Every exponent at least 1 and below a.
opaque
  belowChecker : Tree
  belowChecker = program
    (split (V "arg") "self" "ac"
      (split (V "ac") "a" "c"
        (split (V "c") "e" "r"
          (split (V "e") "_" "_"
            (same (K termComparer ⋆ (K termComparer ⊗ (V "e" ⊗ V "a"))) (K (atom "True"))
              (V "self" ⋆ (V "self" ⊗ (V "a" ⊗ V "r")))
              (K (atom "False")))
            (K (atom "False")))
          (K (atom "True")))
        (K Nil))
      (K Nil))

  belowChecks : ∀ A c → Gives belowChecker (belowChecker ∙ term A ∙ term c) (truth (belowᵇ A c))
  belowChecks A 𝟎 = gives (computed refl)
  belowChecks A (ω^ 𝟎 + c) = gives $ step refl $ step refl $ step refl $ atomᵉ (computed refl) quoteᵉ
  belowChecks A (ω^ (ω^ e + f) + c) with lessᵇ (ω^ e + f) A | termCompares (ω^ e + f) A
  ... | true | g = gives $ step refl $ step refl $ step refl $ step refl $
    sameᵉ (invoke refl refl g) quoteᵉ (invoke refl refl (belowChecks A c))
  ... | false | g = gives $ step refl $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl g) quoteᵉ (λ ()) quoteᵉ

-- The term of a code, with fuel.
opaque
  termDecoder : Tree
  termDecoder = program
    (split (V "arg") "self" "fc"
      (split (V "fc") "f" "c"
        (split (V "f") "_" "g"
          (split (V "c") "_" "c′"
            (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c′"))
              (split (V "u") "i" "j"
                ((V "self" ⋆ (V "self" ⊗ (V "g" ⊗ V "i"))) ⊗ (V "self" ⋆ (V "self" ⊗ (V "g" ⊗ V "j"))))
                (K Nil)))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  termDecodes : ∀ f c → Gives termDecoder (termDecoder ∙ numeral f ∙ numeral c) (term (dec f c))
  termDecodes ℕ.zero c = gives (computed refl)
  termDecodes (ℕ.suc f) ℕ.zero = gives (computed refl)
  termDecodes (ℕ.suc f) (ℕ.suc c) = gives $ step refl $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs c)) $ step refl $
      pairᵉ (invoke refl refl (termDecodes f (proj₁ (diagonal c))))
        (invoke refl refl (termDecodes f (proj₂ (diagonal c))))

-- The limit part a code i gives in the block of ω^a: its term, if normal with
-- exponents in [1, a), and 𝟎 otherwise.
opaque
  limitReader : Tree
  limitReader = program
    (split (V "arg") "a" "i"
      (bind "t" (K termDecoder ⋆ (K termDecoder ⊗ ((K (atom "S") ⊗ V "i") ⊗ V "i")))
        (same (K normalChecker ⋆ (K normalChecker ⊗ V "t")) (K (atom "True"))
          (same (K belowChecker ⋆ (K belowChecker ⊗ (V "a" ⊗ V "t"))) (K (atom "True")) (V "t") (K Nil))
          (K Nil)))
      (K Nil))

  limitReading : ∀ A i t (nt bt : Bool) →
    Gives termDecoder (termDecoder ∙ numeral (ℕ.suc i) ∙ numeral i) (term t) →
    Gives normalChecker (normalChecker ∙ term t) (truth nt) →
    Gives belowChecker (belowChecker ∙ term A ∙ term t) (truth bt) →
    Gives limitReader (term A ∙ numeral i) (term (if nt then (if bt then t else 𝟎) else 𝟎))
  limitReading A i t false bt gd gn gb = gives $ step refl $ letᵉ (invoke refl refl gd) $
    otherᵉ (invoke refl refl gn) quoteᵉ (λ ()) quoteᵉ
  limitReading A i t true false gd gn gb = gives $ step refl $ letᵉ (invoke refl refl gd) $
    sameᵉ (invoke refl refl gn) quoteᵉ $ otherᵉ (invoke refl refl gb) quoteᵉ (λ ()) quoteᵉ
  limitReading A i t true true gd gn gb = gives $ step refl $ letᵉ (invoke refl refl gd) $
    sameᵉ (invoke refl refl gn) quoteᵉ $ sameᵉ (invoke refl refl gb) quoteᵉ (computed refl)

limitReads : ∀ A i → Gives limitReader (term A ∙ numeral i) (term (checkᶜ A (dec (ℕ.suc i) i)))
limitReads A i = limitReading A i t (normalᵇ t) (belowᵇ A t)
  (termDecodes (ℕ.suc i) i) (normalChecks t) (belowChecks A t)
  where t = dec (ℕ.suc i) i

-- The order of the ranks of the block of ω^a: limit parts first, then finite parts.
blockBody : Px
blockBody =
  split (V "arg") "c" "d"
    (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c"))
      (bind "v" (K unpairer ⋆ (K unpairer ⊗ V "d"))
        (split (V "u") "i" "n"
          (split (V "v") "j" "m"
            (bind "x" (K limitReader ⋆ (V "a" ⊗ V "i"))
              (bind "y" (K limitReader ⋆ (V "a" ⊗ V "j"))
                (same (K termComparer ⋆ (K termComparer ⊗ (V "x" ⊗ V "y"))) (K (atom "True")) (K (atom "True"))
                  (same (V "x") (V "y") (K comparer ⋆ (K comparer ⊗ (V "n" ⊗ V "m"))) (K (atom "False"))))))
            (K Nil))
          (K Nil))))
    (K Nil)

opaque
  blockCode : Tree
  blockCode = compile ("arg" ∷ "a" ∷ []) blockBody

blockP : Cnf → Tree
blockP A = Clo (term A ∙ Nil) blockCode

opaque
  unfolding blockCode

  coreBlock : ∀ A c d i n j m x y →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
    Gives limitReader (term A ∙ numeral i) (term x) →
    Gives limitReader (term A ∙ numeral j) (term y) →
    Gives (blockP A) (numeral c ∙ numeral d) (truth (blockᵇ x n y m))
  coreBlock A c d i n j m x y uc ud gx gy with lessᵇ x y | termCompares x y
  ... | true | g = gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
    step refl $ step refl $ letᵉ (invoke refl refl gx) $ letᵉ (invoke refl refl gy) $
      sameᵉ (invoke refl refl g) quoteᵉ quoteᵉ
  ... | false | g with x ≟ᶜ y
  ...   | yes refl = gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
    step refl $ step refl $ letᵉ (invoke refl refl gx) $ letᵉ (invoke refl refl gy) $
      otherᵉ (invoke refl refl g) quoteᵉ (λ ()) $
        sameᵉ (computed refl) (computed refl) (invoke refl refl (compares n m))
  ...   | no differ = gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
    step refl $ step refl $ letᵉ (invoke refl refl gx) $ letᵉ (invoke refl refl gy) $
      otherᵉ (invoke refl refl g) quoteᵉ (λ ()) $
        otherᵉ (computed refl) (computed refl) (λ eq → differ (term-injective eq)) quoteᵉ

blockG : ∀ A c d → Gives (blockP A) (numeral c ∙ numeral d)
  (truth (does (Block._⊏?_ A (Block.decode A c) (Block.decode A d))))
blockG A c d = subst (λ b → Gives (blockP A) (numeral c ∙ numeral d) (truth b)) (Ranks.orders A c d)
  (coreBlock A c d i n j m (Ranks.limitOf A c) (Ranks.limitOf A d) (unpairs c) (unpairs d)
    (limitReads A i) (limitReads A j))
  where
    i = proj₁ (diagonal c)
    n = proj₂ (diagonal c)
    j = proj₁ (diagonal d)
    m = proj₂ (diagonal d)

-- Along the stack, a singleton compares as nothing below itself.
cmpBlockP : O → Tree
cmpBlockP ⟨ 𝟎 ∣ _ ⟩ = falseP
cmpBlockP ⟨ ω^ a + b ∣ _ ⟩ = blockP (ω^ a + b)

cmpBlockG : ∀ e {T} c d → Gives (cmpBlockP e) (numeral c ∙ numeral d)
  (truth (does (_≺?_ {e ∷ T} (inj₂ (blockOf e c)) (inj₂ (blockOf e d)))))
cmpBlockG ⟨ 𝟎 ∣ _ ⟩ c d = falseG _
cmpBlockG ⟨ ω^ a + b ∣ _ ⟩ c d = blockG (ω^ a + b) c d

cmpP : ∀ {T} → Stack T → Tree
cmpP (bottom e) = cmpBlockP e
cmpP (over e s) = Clo (cmpBlockP e ∙ cmpP s ∙ Nil) cmpCode

opaque
  unfolding cmpCode

  coreCmp : ∀ e {e′ T} (s : Stack (e′ ∷ T)) c d i n j m →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
    Gives (cmpBlockP e) (numeral n ∙ numeral m)
      (truth (does (_≺?_ {e ∷ e′ ∷ T} (inj₂ (blockOf e n)) (inj₂ (blockOf e m))))) →
    Gives (cmpP s) (numeral n ∙ numeral m) (truth (does (rankOf s n ≺? rankOf s m))) →
    Gives (cmpP (over e s)) (numeral c ∙ numeral d) (truth (does (choice e s (i , n) ≺? choice e s (j , m))))
  coreCmp e s c d ℕ.zero n ℕ.zero m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ atomᵉ (computed refl) $ atomᵉ (computed refl) $ invoke refl refl gTop
  coreCmp e s c d ℕ.zero n (ℕ.suc j) m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ atomᵉ (computed refl) $ step refl quoteᵉ
  coreCmp e s c d (ℕ.suc i) n ℕ.zero m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ step refl $ atomᵉ (computed refl) quoteᵉ
  coreCmp e s c d (ℕ.suc i) n (ℕ.suc j) m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ step refl $ step refl $ invoke refl refl gLow

cmpG : ∀ {T} (st : Stack T) c d → Gives (cmpP st) (numeral c ∙ numeral d) (truth (does (rankOf st c ≺? rankOf st d)))
cmpG (bottom e) c d = cmpBlockG e {[]} c d
cmpG (over e {e′} {T} s) c d =
  coreCmp e s c d i n j m (unpairs c) (unpairs d) (cmpBlockG e {e′ ∷ T} n m) (cmpG s n m)
  where
    i = proj₁ (diagonal c)
    n = proj₂ (diagonal c)
    j = proj₁ (diagonal d)
    m = proj₂ (diagonal d)

-- Slots: 0 for a singleton, the parity of the finite part in a power block.
topSlotP : O → Tree
topSlotP ⟨ 𝟎 ∣ _ ⟩ = zeroP
topSlotP ⟨ ω^ _ + _ ∣ _ ⟩ = colourP 1

private
  widened : ∀ {m} b → toℕ (widen {m} b) ≡ toℕ b
  widened zero = refl
  widened (suc zero) = refl

topSlotG : ∀ e {T} c → Gives (topSlotP e) (numeral c) (numeral (toℕ (slot {e ∷ T} (inj₂ (blockOf e c)))))
topSlotG ⟨ 𝟎 ∣ _ ⟩ c = zeroG _
topSlotG ⟨ ω^ _ + _ ∣ _ ⟩ c = subst (λ x → Gives (colourP 1) (numeral c) (numeral x)) (sym (widened _)) (colourG 1 c)

slotP : ∀ {T} → Stack T → Tree
slotP (bottom e) = topSlotP e
slotP (over e s) = Clo (topSlotP e ∙ slotP s ∙ Nil) slotsCode

opaque
  unfolding slotsCode

  coreSlot : ∀ e {e′ T} (s : Stack (e′ ∷ T)) c i n →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives (topSlotP e) (numeral n) (numeral (toℕ (slot {e ∷ e′ ∷ T} (inj₂ (blockOf e n))))) →
    Gives (slotP s) (numeral n) (numeral (toℕ (slot (rankOf s n)))) →
    Gives (slotP (over e s)) (numeral c) (numeral (toℕ (slot (choice e s (i , n)))))
  coreSlot e s c ℕ.zero n uc gTop gLow =
    gives $ letᵉ (invoke refl refl uc) $ step refl $ atomᵉ (computed refl) (invoke refl refl gTop)
  coreSlot e s c (ℕ.suc i) n uc gTop gLow =
    gives $ letᵉ (invoke refl refl uc) $ step refl $ step refl $
      pairᵉ quoteᵉ (pairᵉ quoteᵉ (invoke refl refl gLow))

slotG : ∀ {T} (st : Stack T) c → Gives (slotP st) (numeral c) (numeral (toℕ (slot (rankOf st c))))
slotG (bottom e) c = topSlotG e {[]} c
slotG (over e {e′} {T} s) c =
  coreSlot e s c (proj₁ (diagonal c)) (proj₂ (diagonal c)) (unpairs c) (topSlotG e {e′ ∷ T} _)
    (slotG s (proj₂ (diagonal c)))

-- Every atom of the programs is in the stock.
private
  small-term : ∀ A → Small (term A)
  small-term 𝟎 = _
  small-term (ω^ a + b) = small-term a , small-term b

  opaque
    unfolding termComparer normalChecker belowChecker termDecoder limitReader blockCode
      falseP zeroP idP cmpCode finalCode colourCode slotsCode comparer unpairer evener

    small-cmpBlockP : ∀ e → Small (cmpBlockP e)
    small-cmpBlockP ⟨ 𝟎 ∣ _ ⟩ = toWitness {a? = small? falseP} _
    small-cmpBlockP ⟨ ω^ a + b ∣ _ ⟩ = _ , (small-term (ω^ a + b) , _) , toWitness {a? = small? blockCode} _ , _

    small-cmpP : ∀ {T} (st : Stack T) → Small (cmpP st)
    small-cmpP (bottom e) = small-cmpBlockP e
    small-cmpP (over e s) = _ , (small-cmpBlockP e , small-cmpP s , _) , toWitness {a? = small? cmpCode} _ , _

    small-topSlotP : ∀ e → Small (topSlotP e)
    small-topSlotP ⟨ 𝟎 ∣ _ ⟩ = toWitness {a? = small? zeroP} _
    small-topSlotP ⟨ ω^ _ + _ ∣ _ ⟩ = toWitness {a? = small? (colourP 1)} _

    small-slotP : ∀ {T} (st : Stack T) → Small (slotP st)
    small-slotP (bottom e) = small-topSlotP e
    small-slotP (over e s) = _ , (small-topSlotP e , small-slotP s , _) , toWitness {a? = small? slotsCode} _ , _

-- Every 0 < α < ε₀ in its Cantor presentation is computed by PX programs.
presented : ∀ {a b} (n : Normal (ω^ a + b)) → Computed (presentation n) slot
presented n = record
  { point = rankOf (stack n)
  ; decodes = λ _ → refl
  ; lt = cmpP (stack n)
  ; sl = slotP (stack n)
  ; small-lt = small-cmpP (stack n)
  ; small-sl = small-slotP (stack n)
  ; ordered = cmpG (stack n)
  ; slotted = slotG (stack n)
  }

-- The classes of Classes at every 0 < α < ε₀, for PX programs.
module At {a b} (n : Normal (ω^ a + b)) = Classes (presentation n) (normal n) (presented n)

-- With excluded middle only to read the two-case form: the Markov class is
-- contained in the K class, the family computed from the test code alone, and
-- the K class in the class of index tests given by procedures.
module _ {a b} (n : Normal (ω^ a + b)) (S : Space) where
  open Level.Over (presentation n) S using (Markov; Procedure) renaming (K to Kᶜ)

  belowε₀ : Classical → ∀ A → (Markov A → Kᶜ A) × (Kᶜ A → Procedure A)
  belowε₀ = At.classes n S
