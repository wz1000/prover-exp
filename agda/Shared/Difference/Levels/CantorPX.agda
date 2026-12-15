{-# OPTIONS --safe #-}

-- PX programs that compare codes and give slots at every Cantor stack. Each
-- is a closure over the programs for the highest block and for the blocks
-- below, with one fixed body; so every ordinal below ω^ω with its Cantor
-- presentation is computed by PX programs, and the classes of Classes are
-- related there as at ω for PX programs.
module Shared.Difference.Levels.CantorPX where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.Nat as ℕ using (ℕ; _<_; _<?_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (<-cmp; <-asym; <-irrefl)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using (Vec; []; _∷_)
open import Function using (_$_)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Relation.Binary.PropositionalEquality using (subst)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes using (Small; small?)
open import Shared.Difference.Omega.PX.Stages using
  (comparer; compares; evener; evens; even; unpairer; unpairs; truth)
open import Shared.Difference.Levels.PXSwitching using (Computed; module Classes)
open import Shared.Difference.Levels.PXOrders using (evenZero; oddOne)
open import Shared.Difference.Levels.Interleaved using (parity; parities)
open import Shared.Difference.Levels.CantorTrees using (topSlotEq)
open import Shared.Difference.Levels.Cantor
import Shared.Difference.Levels.VectorBlock as V

doesYes : ∀ {A : Set} (d : Dec A) → A → does d ≡ true
doesYes (yes _) _ = refl
doesYes (no ¬a) a = ⊥-elim (¬a a)

doesNo : ∀ {A : Set} (d : Dec A) → ¬ A → does d ≡ false
doesNo (yes a) ¬a = ⊥-elim (¬a a)
doesNo (no _) _ = refl

does-iff : ∀ {A B : Set} → (A → B) → (B → A) → (da : Dec A) (db : Dec B) → does da ≡ does db
does-iff f g (yes a) (yes b) = refl
does-iff f g (yes a) (no nb) = ⊥-elim (nb (f a))
does-iff f g (no na) (yes b) = ⊥-elim (na (g b))
does-iff f g (no na) (no nb) = refl

opaque
  lessP : Tree
  lessP = program (K comparer ⋆ (K comparer ⊗ V "arg"))

  lessG : ∀ c d → Gives lessP (numeral c ∙ numeral d) (truth (does (c <? d)))
  lessG c d = gives (invoke refl refl (compares c d))

  falseP : Tree
  falseP = program (K (truth false))

  falseG : ∀ w → Gives falseP w (truth false)
  falseG w = gives quoteᵉ

  zeroP : Tree
  zeroP = program (K Zero)

  zeroG : ∀ w → Gives zeroP w Zero
  zeroG w = gives quoteᵉ

  idP : Tree
  idP = program (V "arg")

  idG : ∀ w → Gives idP w w
  idG w = gives (computed refl)

-- Lexicographic comparison: first coefficients, then the rest by the closed-over program.
lexBody : Px
lexBody =
  split (V "arg") "c" "d"
    (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c"))
      (bind "v" (K unpairer ⋆ (K unpairer ⊗ V "d"))
        (split (V "u") "i" "n"
          (split (V "v") "j" "m"
            (same (K comparer ⋆ (K comparer ⊗ (V "i" ⊗ V "j"))) (K (atom "True")) (K (atom "True"))
              (same (K comparer ⋆ (K comparer ⊗ (V "j" ⊗ V "i"))) (K (atom "True")) (K (atom "False"))
                (V "rest" ⋆ (V "n" ⊗ V "m"))))
            (K Nil))
          (K Nil))))
    (K Nil)

opaque
  lexCode : Tree
  lexCode = compile ("arg" ∷ "rest" ∷ []) lexBody

lexP : ℕ → Tree
lexP ℕ.zero = lessP
lexP (ℕ.suc k) = Clo (lexP k ∙ Nil) lexCode

opaque
  unfolding lexCode

  coreLex : ∀ k c d i n j m →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
    (d1 : Dec (i < j)) (d2 : Dec (j < i)) →
    Gives comparer (comparer ∙ numeral i ∙ numeral j) (truth (does d1)) →
    Gives comparer (comparer ∙ numeral j ∙ numeral i) (truth (does d2)) →
    Gives (lexP k) (numeral n ∙ numeral m) (truth (does (lex? (vecOf k n) (vecOf k m)))) →
    Gives (lexP (ℕ.suc k)) (numeral c ∙ numeral d) (truth (does (lex? (i ∷ vecOf k n) (j ∷ vecOf k m))))
  coreLex k c d i n j m uc ud (yes lt) _ g1 g2 g3 =
    subst (λ b → Gives (lexP (ℕ.suc k)) (numeral c ∙ numeral d) (truth b))
      (sym (doesYes (lex? (i ∷ vecOf k n) (j ∷ vecOf k m)) (inj₁ lt))) $
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ sameᵉ (invoke refl refl g1) quoteᵉ quoteᵉ
  coreLex k c d i n j m uc ud (no _) (yes gt) g1 g2 g3 =
    subst (λ b → Gives (lexP (ℕ.suc k)) (numeral c ∙ numeral d) (truth b))
      (sym (doesNo (lex? (i ∷ vecOf k n) (j ∷ vecOf k m)) above)) $
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ otherᵉ (invoke refl refl g1) quoteᵉ (λ ()) $
        sameᵉ (invoke refl refl g2) quoteᵉ quoteᵉ
    where
      above : ¬ ((i ∷ vecOf k n) V.⊏ (j ∷ vecOf k m))
      above (inj₁ lt) = <-asym lt gt
      above (inj₂ (refl , _)) = <-irrefl refl gt
  coreLex k c d i n j m uc ud (no ¬lt) (no ¬gt) g1 g2 g3 with <-cmp i j
  ... | tri< lt _ _ = ⊥-elim (¬lt lt)
  ... | tri> _ _ gt = ⊥-elim (¬gt gt)
  ... | tri≈ _ refl _ =
    subst (λ b → Gives (lexP (ℕ.suc k)) (numeral c ∙ numeral d) (truth b))
      (does-iff (λ x → inj₂ (refl , x)) back (lex? (vecOf k n) (vecOf k m)) (lex? (i ∷ vecOf k n) (i ∷ vecOf k m))) $
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ otherᵉ (invoke refl refl g1) quoteᵉ (λ ()) $
        otherᵉ (invoke refl refl g2) quoteᵉ (λ ()) $ invoke refl refl g3
    where
      back : (i ∷ vecOf k n) V.⊏ (i ∷ vecOf k m) → vecOf k n V.⊏ vecOf k m
      back (inj₁ lt) = ⊥-elim (<-irrefl refl lt)
      back (inj₂ (_ , x)) = x

lexG : ∀ k c d → Gives (lexP k) (numeral c ∙ numeral d) (truth (does (lex? (vecOf k c) (vecOf k d))))
lexG ℕ.zero c d =
  subst (λ b → Gives lessP (numeral c ∙ numeral d) (truth b)) (does-iff inj₁ back (c <? d) (lex? _ _)) (lessG c d)
  where
    back : (c ∷ []) V.⊏ (d ∷ []) → c < d
    back (inj₁ lt) = lt
    back (inj₂ (_ , ()))
lexG (ℕ.suc k) c d =
  coreLex k c d i n j m (unpairs c) (unpairs d) (i <? j) (j <? i) (compares i j) (compares j i) (lexG k n m)
  where
    i = proj₁ (diagonal c)
    n = proj₂ (diagonal c)
    j = proj₁ (diagonal d)
    m = proj₂ (diagonal d)

blockP : ℕ → Tree
blockP ℕ.zero = falseP
blockP (ℕ.suc k) = lexP k

blockG : ∀ e {T} c d → Gives (blockP e) (numeral c ∙ numeral d)
  (truth (does (_≺?_ {e ∷ T} (inj₂ (blockOf e c)) (inj₂ (blockOf e d)))))
blockG ℕ.zero c d = falseG _
blockG (ℕ.suc k) c d = lexG k c d

-- A first component 0 is the highest block.
cmpBody : Px
cmpBody =
  split (V "arg") "c" "d"
    (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c"))
      (bind "v" (K unpairer ⋆ (K unpairer ⊗ V "d"))
        (split (V "u") "i" "n"
          (split (V "v") "j" "m"
            (split (V "i") "s" "i′"
              (split (V "j") "s" "j′" (V "low" ⋆ (V "n" ⊗ V "m")) (K (atom "True")))
              (split (V "j") "s" "j′" (K (atom "False")) (V "top" ⋆ (V "n" ⊗ V "m"))))
            (K Nil))
          (K Nil))))
    (K Nil)

opaque
  cmpCode : Tree
  cmpCode = compile ("arg" ∷ "top" ∷ "low" ∷ []) cmpBody

cmpP : ∀ {T} → Stack T → Tree
cmpP (bottom e) = blockP e
cmpP (over e s) = Clo (blockP e ∙ cmpP s ∙ Nil) cmpCode

opaque
  unfolding cmpCode

  coreCmp : ∀ e {e′ T} (s : Stack (e′ ∷ T)) c d i n j m →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
    Gives (blockP e) (numeral n ∙ numeral m)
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
cmpG (bottom e) c d = blockG e {[]} c d
cmpG (over e {e′} {T} s) c d = coreCmp e s c d i n j m (unpairs c) (unpairs d) (blockG e {e′ ∷ T} n m) (cmpG s n m)
  where
    i = proj₁ (diagonal c)
    n = proj₂ (diagonal c)
    j = proj₁ (diagonal d)
    m = proj₂ (diagonal d)

-- The last coefficient, by unpairing k times, and its parity.
finalBody : Px
finalBody =
  bind "u" (K unpairer ⋆ (K unpairer ⊗ V "arg"))
    (split (V "u") "i" "n" (V "rest" ⋆ V "n") (K Nil))

colourBody : Px
colourBody =
  bind "f" (V "fin" ⋆ V "arg")
    (same (K evener ⋆ (K evener ⊗ V "f")) (K (atom "True")) (K (numeral 0)) (K (numeral 1)))

opaque
  finalCode colourCode : Tree
  finalCode = compile ("arg" ∷ "rest" ∷ []) finalBody
  colourCode = compile ("arg" ∷ "fin" ∷ []) colourBody

finalP : ℕ → Tree
finalP ℕ.zero = idP
finalP (ℕ.suc k) = Clo (finalP k ∙ Nil) finalCode

colourP : ℕ → Tree
colourP k = Clo (finalP k ∙ Nil) colourCode

private
  colourAt : ∀ n p → parity n ≡ p → toℕ (n mod 2) ≡ toℕ p
  colourAt n p eq = cong toℕ (trans (parities n) eq)

opaque
  unfolding finalCode colourCode

  finalStep : ∀ k c i n → Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives (finalP k) (numeral n) (numeral (V.final (vecOf k n))) →
    Gives (finalP (ℕ.suc k)) (numeral c) (numeral (V.final (vecOf k n)))
  finalStep k c i n uc g = gives $ letᵉ (invoke refl refl uc) $ step refl $ invoke refl refl g

  colourStep : ∀ k c f → Gives (finalP k) (numeral c) (numeral f) →
    Gives (colourP k) (numeral c) (numeral (toℕ (f mod 2)))
  colourStep k c f gf with even f in ef | evens f
  ... | true | g = subst (λ x → Gives (colourP k) (numeral c) (numeral x)) (sym (colourAt f zero (evenZero f ef))) $
    gives $ letᵉ (invoke refl refl gf) $ sameᵉ (invoke refl refl g) quoteᵉ quoteᵉ
  ... | false | g = subst (λ x → Gives (colourP k) (numeral c) (numeral x)) (sym (colourAt f (suc zero) (oddOne f ef))) $
    gives $ letᵉ (invoke refl refl gf) $ otherᵉ (invoke refl refl g) quoteᵉ (λ ()) quoteᵉ

finalG : ∀ k c → Gives (finalP k) (numeral c) (numeral (V.final (vecOf k c)))
finalG ℕ.zero c = idG _
finalG (ℕ.suc k) c = finalStep k c (proj₁ (diagonal c)) (proj₂ (diagonal c)) (unpairs c) (finalG k (proj₂ (diagonal c)))

colourG : ∀ k c → Gives (colourP k) (numeral c) (numeral (toℕ (V.colour (vecOf k c))))
colourG k c = colourStep k c (V.final (vecOf k c)) (finalG k c)

topSlotP : ℕ → Tree
topSlotP ℕ.zero = zeroP
topSlotP (ℕ.suc k) = colourP k

topSlotG : ∀ e {T} c → Gives (topSlotP e) (numeral c) (numeral (toℕ (slot {e ∷ T} (inj₂ (blockOf e c)))))
topSlotG ℕ.zero c = zeroG _
topSlotG (ℕ.suc k) {T} c = subst (λ x → Gives (colourP k) (numeral c) (numeral x))
  (sym (topSlotEq {k} {T} (vecOf k c))) (colourG k c)

-- A first component 0 is the highest block; the lower slots are shifted by two.
slotBody : Px
slotBody =
  bind "u" (K unpairer ⋆ (K unpairer ⊗ V "arg"))
    (split (V "u") "i" "n"
      (split (V "i") "s" "i′"
        (K (atom "S") ⊗ (K (atom "S") ⊗ (V "low" ⋆ V "n")))
        (V "top" ⋆ V "n"))
      (K Nil))

opaque
  slotsCode : Tree
  slotsCode = compile ("arg" ∷ "top" ∷ "low" ∷ []) slotBody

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
  coreSlot e s c (proj₁ (diagonal c)) (proj₂ (diagonal c)) (unpairs c) (topSlotG e {e′ ∷ T} _) (slotG s (proj₂ (diagonal c)))

-- Every atom of the programs is in the stock.
private
  opaque
    unfolding lessP falseP zeroP idP lexCode cmpCode finalCode colourCode slotsCode comparer evener unpairer

    small-lexP : ∀ k → Small (lexP k)
    small-lexP ℕ.zero = toWitness {a? = small? lessP} _
    small-lexP (ℕ.suc k) = _ , (small-lexP k , _) , toWitness {a? = small? lexCode} _ , _

    small-blockP : ∀ e → Small (blockP e)
    small-blockP ℕ.zero = toWitness {a? = small? falseP} _
    small-blockP (ℕ.suc k) = small-lexP k

    small-cmpP : ∀ {T} (st : Stack T) → Small (cmpP st)
    small-cmpP (bottom e) = small-blockP e
    small-cmpP (over e s) = _ , (small-blockP e , small-cmpP s , _) , toWitness {a? = small? cmpCode} _ , _

    small-finalP : ∀ k → Small (finalP k)
    small-finalP ℕ.zero = toWitness {a? = small? idP} _
    small-finalP (ℕ.suc k) = _ , (small-finalP k , _) , toWitness {a? = small? finalCode} _ , _

    small-topSlotP : ∀ e → Small (topSlotP e)
    small-topSlotP ℕ.zero = toWitness {a? = small? zeroP} _
    small-topSlotP (ℕ.suc k) = _ , (small-finalP k , _) , toWitness {a? = small? colourCode} _ , _

    small-slotP : ∀ {T} (st : Stack T) → Small (slotP st)
    small-slotP (bottom e) = small-topSlotP e
    small-slotP (over e s) = _ , (small-topSlotP e , small-slotP s , _) , toWitness {a? = small? slotsCode} _ , _

presented : ∀ {T} (st : Stack T) (sorted : Sorted T) → Computed (cantor st sorted) slot
presented st sorted = record
  { point = rankOf st
  ; decodes = λ _ → refl
  ; lt = cmpP st
  ; sl = slotP st
  ; small-lt = small-cmpP st
  ; small-sl = small-slotP st
  ; ordered = cmpG st
  ; slotted = slotG st
  }

-- The classes of Classes at every ordinal below ω^ω, for PX programs.
module At {T} (st : Stack T) (sorted : Sorted T) = Classes (cantor st sorted) (normal st sorted) (presented st sorted)

-- At ω^k and at ω·(k + 1).
module AtPower (k : ℕ) = At (bottom k) tt
module AtMultiple (k : ℕ) = At (times k) (timesSorted k)
