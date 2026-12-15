{-# OPTIONS --safe #-}

-- Tree programs that compare codes and give slots at every Cantor stack, built
-- along the stack: the first component of the diagonal pair of a code says
-- whether it is in the highest block, and the coefficients of a power are
-- compared lexicographically by unpairing again. So every ordinal below ω^ω
-- with its Cantor presentation is computed by tree programs, and the classes
-- of Classes are related there as at ω, with no hypothesis.
module Shared.Difference.Levels.CantorTrees where

open import Shared.Difference.Omega.Programs renaming (decode to natnum)
open import Shared.Difference.Levels.TreeSwitching using (Computed; bit; module Classes)
open import Shared.Difference.Levels.TreeOrders using
  (zeroBit; oneBit; less; lessens; lessNum; bit-iff; natBy)
open import Shared.Difference.Levels.Interleaved using (parity; chosen; parities)
open import Shared.Difference.Levels.Cantor
import Shared.Difference.Levels.VectorBlock as V
open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ; _<_; _<?_)
open import Data.Nat.Properties using (<-cmp; <-asym; <-irrefl)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using (Vec; _∷_; [])
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

bitYes : ∀ {A : Set} (d : Dec A) → A → bit d ≡ 1
bitYes (yes _) _ = refl
bitYes (no ¬a) a = ⊥-elim (¬a a)

bitNo : ∀ {A : Set} (d : Dec A) → ¬ A → bit d ≡ 0
bitNo (yes a) ¬a = ⊥-elim (¬a a)
bitNo (no _) _ = refl

private
  halvesOf unpaired : Tree
  halvesOf = pair (snd ∘ fst) (snd ∘ snd)
  unpaired = pair (diagonalPair ∘ fst) (diagonalPair ∘ snd)

-- Lexicographic comparison by first coefficients, then by the rest.
lexStep : Tree → Tree
lexStep r = branch (less ∘ pair (fst ∘ fst) (fst ∘ snd))
  (pair zeroBit
    (pair (branch (less ∘ pair (fst ∘ snd) (fst ∘ fst))
            (pair zeroBit (pair (r ∘ halvesOf) zeroBit)))
      oneBit))

lexT : ℕ → Tree
lexT ℕ.zero = less
lexT (ℕ.suc k) = lexStep (lexT k) ∘ unpaired

decideLex : ∀ {k} i j (v w : Vec ℕ k) r3 (d1 : Dec (i < j)) (d2 : Dec (j < i)) →
  read r3 ≡ just (bit (lex? v w)) →
  read (select (just (bit d1)) (ø · ø) (select (just (bit d2)) (ø · ø) r3 (ø · ø)) ((ø · ø) · ø)) ≡
    just (bit (lex? (i ∷ v) (j ∷ w)))
decideLex i j v w r3 (yes lt) _ _ = cong just (sym (bitYes (lex? (i ∷ v) (j ∷ w)) (inj₁ lt)))
decideLex i j v w r3 (no _) (yes gt) _ = cong just (sym (bitNo (lex? (i ∷ v) (j ∷ w)) above))
  where
    above : ¬ ((i ∷ v) V.⊏ (j ∷ w))
    above (inj₁ lt) = <-asym lt gt
    above (inj₂ (refl , _)) = <-irrefl refl gt
decideLex i j v w r3 (no ¬lt) (no ¬gt) h3 with <-cmp i j
... | tri< lt _ _ = ⊥-elim (¬lt lt)
... | tri> _ _ gt = ⊥-elim (¬gt gt)
... | tri≈ _ refl _ = trans h3 (cong just (bit-iff (λ x → inj₂ (refl , x)) back (lex? v w) (lex? (i ∷ v) (i ∷ w))))
  where
    back : (i ∷ v) V.⊏ (i ∷ w) → v V.⊏ w
    back (inj₁ lt) = ⊥-elim (<-irrefl refl lt)
    back (inj₂ (_ , x)) = x

mutual
  lexL : ∀ k x y → read (run (lexT k) (x · y)) ≡ just (bit (lex? (vecOf k (nat x)) (vecOf k (nat y))))
  lexL ℕ.zero x y = trans (lessens x y) (cong just (bit-iff inj₁ back (nat x <? nat y) (lex? _ _)))
    where
      back : (nat x ∷ []) V.⊏ (nat y ∷ []) → nat x < nat y
      back (inj₁ lt) = lt
      back (inj₂ (_ , ()))
  lexL (ℕ.suc k) x y =
    lexU k (proj₁ (diagonal (nat x))) (proj₂ (diagonal (nat x))) (proj₁ (diagonal (nat y))) (proj₂ (diagonal (nat y)))

  lexU : ∀ k i n j m → read (run (lexStep (lexT k)) ((num i · num n) · (num j · num m))) ≡
    just (bit (lex? (i ∷ vecOf k n) (j ∷ vecOf k m)))
  lexU k i n j m =
    trans (cong₂ (λ r1 r2 → read (select r1 (ø · ø) (select r2 (ø · ø) r3 (ø · ø)) ((ø · ø) · ø)))
      (lessNum i j) (lessNum j i))
    (decideLex i j (vecOf k n) (vecOf k m) r3 (i <? j) (j <? i)
      (trans (lexL k (num n) (num m)) (cong₂ (λ a b → just (bit (lex? (vecOf k a) (vecOf k b)))) (natnum n) (natnum m))))
    where r3 = run (lexT k) (num n · num m)

blockT : ℕ → Tree
blockT ℕ.zero = zeroBit
blockT (ℕ.suc k) = lexT k

blockL : ∀ e {T} x y →
  read (run (blockT e) (x · y)) ≡ just (bit (_≺?_ {e ∷ T} (inj₂ (blockOf e (nat x))) (inj₂ (blockOf e (nat y)))))
blockL ℕ.zero x y = refl
blockL (ℕ.suc k) x y = lexL k x y

-- On the unpaired codes: a first component 0 is the highest block.
cmpStep : ℕ → Tree → Tree
cmpStep e r = branch (fst ∘ fst)
  (pair (branch (fst ∘ snd) (pair (blockT e ∘ halvesOf) (pair zeroBit zeroBit)))
    (pair lower lower))
  where lower = branch (fst ∘ snd) (pair oneBit (pair (r ∘ halvesOf) (r ∘ halvesOf)))

cmpT : ∀ {T} → Stack T → Tree
cmpT (bottom e) = blockT e
cmpT (over e s) = cmpStep e (cmpT s) ∘ unpaired

mutual
  cmpL : ∀ {T} (st : Stack T) x y →
    read (run (cmpT st) (x · y)) ≡ just (bit (rankOf st (nat x) ≺? rankOf st (nat y)))
  cmpL (bottom e) x y = blockL e {[]} x y
  cmpL (over e s) x y =
    stepL e s (proj₁ (diagonal (nat x))) (proj₂ (diagonal (nat x))) (proj₁ (diagonal (nat y))) (proj₂ (diagonal (nat y)))

  stepL : ∀ e {e′ T} (s : Stack (e′ ∷ T)) i n j m →
    read (run (cmpStep e (cmpT s)) ((num i · num n) · (num j · num m))) ≡
      just (bit (choice e s (i , n) ≺? choice e s (j , m)))
  stepL e {e′} {T} s ℕ.zero n ℕ.zero m = trans (blockL e {e′ ∷ T} (num n) (num m))
    (cong₂ (λ a b → just (bit (_≺?_ {e ∷ e′ ∷ T} (inj₂ (blockOf e a)) (inj₂ (blockOf e b))))) (natnum n) (natnum m))
  stepL e s ℕ.zero n (ℕ.suc j) m = refl
  stepL e s (ℕ.suc i) n ℕ.zero m = refl
  stepL e s (ℕ.suc i) n (ℕ.suc j) m = trans (cmpL s (num n) (num m))
    (cong₂ (λ a b → just (bit (rankOf s a ≺? rankOf s b))) (natnum n) (natnum m))

-- The last coefficient, by unpairing k times, and its parity.
lastT : ℕ → Tree
lastT ℕ.zero = ø
lastT (ℕ.suc k) = lastT k ∘ (snd ∘ diagonalPair)

lastL : ∀ k x → nat (run (lastT k) x) ≡ V.final (vecOf k (nat x))
lastL ℕ.zero x = refl
lastL (ℕ.suc k) x = trans (lastL k (num n)) (cong (λ c → V.final (vecOf k c)) (natnum n))
  where n = proj₂ (diagonal (nat x))

colourT : ℕ → Tree
colourT k = branch (pair (lastT k) (const ø)) (pair (const ø) (pair (const ø) (const (ø · ø))))

colourL : ∀ k x → nat (run (colourT k) x) ≡ toℕ (V.colour (vecOf k (nat x)))
colourL k x = trans (cong nat (trans (cong (λ c → select (just c) ø ø (ø · ø)) (lastL k x))
  (chosen f ø ø (ø · ø)))) (trans (natBy (parity f)) (cong toℕ (sym (parities f))))
  where f = V.final (vecOf k (nat x))

topSlotT : ℕ → Tree
topSlotT ℕ.zero = const ø
topSlotT (ℕ.suc k) = colourT k

topSlotEq : ∀ {k T} (v : Vec ℕ (ℕ.suc k)) → toℕ (slot {ℕ.suc k ∷ T} (inj₂ v)) ≡ toℕ (V.colour v)
topSlotEq v with V.colour v
... | zero = refl
... | suc zero = refl

topSlotL : ∀ e {T} x → nat (run (topSlotT e) x) ≡ toℕ (slot {e ∷ T} (inj₂ (blockOf e (nat x))))
topSlotL ℕ.zero x = refl
topSlotL (ℕ.suc k) {T} x = trans (colourL k x) (sym (topSlotEq {k} {T} (vecOf k (nat x))))

slotStep : ℕ → Tree → Tree
slotStep e r = branch fst (pair (topSlotT e ∘ snd) (pair lower lower))
  where lower = pair (const ø) (pair (const ø) (r ∘ snd))

slotT : ∀ {T} → Stack T → Tree
slotT (bottom e) = topSlotT e
slotT (over e s) = slotStep e (slotT s) ∘ diagonalPair

mutual
  slotL : ∀ {T} (st : Stack T) x → nat (run (slotT st) x) ≡ toℕ (slot (rankOf st (nat x)))
  slotL (bottom e) x = topSlotL e {[]} x
  slotL (over e s) x = slotStepL e s (proj₁ (diagonal (nat x))) (proj₂ (diagonal (nat x)))

  slotStepL : ∀ e {e′ T} (s : Stack (e′ ∷ T)) i n →
    nat (run (slotStep e (slotT s)) (num i · num n)) ≡ toℕ (slot (choice e s (i , n)))
  slotStepL e {e′} {T} s ℕ.zero n = trans (topSlotL e {e′ ∷ T} (num n))
    (cong (λ c → toℕ (slot {e ∷ e′ ∷ T} (inj₂ (blockOf e c)))) (natnum n))
  slotStepL e s (ℕ.suc i) n = cong (λ k → ℕ.suc (ℕ.suc k))
    (trans (slotL s (num n)) (cong (λ c → toℕ (slot (rankOf s c))) (natnum n)))

computed : ∀ {T} (st : Stack T) (sorted : Sorted T) → Computed (cantor st sorted) slot
computed st sorted = record
  { rank = rankOf st
  ; decodes = λ _ → refl
  ; lt = cmpT st
  ; sl = slotT st
  ; compares = cmpL st
  ; slots = slotL st
  }

-- The classes of Classes at every ordinal below ω^ω, for tree programs.
module At {T} (st : Stack T) (sorted : Sorted T) = Classes (cantor st sorted) (normal st sorted) (computed st sorted)

-- At ω^k and at ω·(k + 1).
module AtPower (k : ℕ) = At (bottom k) tt
module AtMultiple (k : ℕ) = At (times k) (timesSorted k)
