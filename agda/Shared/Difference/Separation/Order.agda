{-# OPTIONS --safe #-}

-- An order of type ω built online from two kinds of request: a block of pairs
-- appended above everything, and, once for each code, a block of pairs
-- inserted immediately below that code's block and above every other block
-- below it. A code is compared by its key (block, tier, offset), fixed when
-- it is allocated; each stage ends with one pair appended. For every stream
-- of requests the order is a presentation (Levels.Presentation) whose parity
-- is that of the offset: decidable, well-founded, and without a greatest
-- rank. Every rank has finitely many ranks below it only under double
-- negation: an insertion below it can come at any later stage.
module Shared.Difference.Separation.Order where

open import Shared.Difference.Levels.Presentation using (Presentation; flip)
open import Data.Bool using (Bool; true; false)
import Data.Bool.Properties as Boolₚ
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Membership.Propositional.Properties using (∈-upTo⁺)
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ; _+_; _*_; _∸_; _⊔_; z≤n; s≤s)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using
  (<-cmp; <-irrefl; <-asym; <-trans; ≤-refl; ≤-trans; ≤-pred; ≤-total; <-≤-trans; ≤-<-trans;
   m≤m+n; m+[n∸m]≡n; m+n∸m≡n; n∸n≡0; ∸-monoˡ-<; +-monoʳ-<; m≤m⊔n; m≤n⊔m; ≮⇒≥; n≤1+n)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)

data Key : Set where
  ⟨_,_,_⟩ : ℕ → Bool → ℕ → Key

block : Key → ℕ
block ⟨ a , _ , _ ⟩ = a

tier : Key → Bool
tier ⟨ _ , h , _ ⟩ = h

offset : Key → ℕ
offset ⟨ _ , _ , b ⟩ = b

-- Lexicographic: block, then the inserted tier below the appended one, then offset.
data _≺_ : Key → Key → Set where
  blocks : ∀ {a a′ h h′ b b′} → a ℕ.< a′ → ⟨ a , h , b ⟩ ≺ ⟨ a′ , h′ , b′ ⟩
  tiers : ∀ {a b b′} → ⟨ a , false , b ⟩ ≺ ⟨ a , true , b′ ⟩
  offsets : ∀ {a h b b′} → b ℕ.< b′ → ⟨ a , h , b ⟩ ≺ ⟨ a , h , b′ ⟩

≺-irrefl : ∀ {k} → k ≺ k → ⊥
≺-irrefl (blocks lt) = <-irrefl refl lt
≺-irrefl (offsets lt) = <-irrefl refl lt

≺-trans : ∀ {k l m} → k ≺ l → l ≺ m → k ≺ m
≺-trans (blocks p) (blocks q) = blocks (<-trans p q)
≺-trans (blocks p) tiers = blocks p
≺-trans (blocks p) (offsets _) = blocks p
≺-trans tiers (blocks q) = blocks q
≺-trans tiers (offsets _) = tiers
≺-trans (offsets _) (blocks q) = blocks q
≺-trans (offsets _) tiers = tiers
≺-trans (offsets p) (offsets q) = offsets (<-trans p q)

≺-block : ∀ {k l} → k ≺ l → block k ℕ.≤ block l
≺-block (blocks lt) = ℕₚ.<⇒≤ lt
≺-block tiers = ≤-refl
≺-block (offsets _) = ≤-refl

byBlock : ∀ {k l} → block k ℕ.< block l → k ≺ l
byBlock {⟨ _ , _ , _ ⟩} {⟨ _ , _ , _ ⟩} lt = blocks lt

private
  inTier : ∀ a h b b′ → ⟨ a , h , b ⟩ ≺ ⟨ a , h , b′ ⟩ ⊎ ⟨ a , h , b ⟩ ≡ ⟨ a , h , b′ ⟩ ⊎ ⟨ a , h , b′ ⟩ ≺ ⟨ a , h , b ⟩
  inTier a h b b′ with <-cmp b b′
  ... | tri< lt _ _ = inj₁ (offsets lt)
  ... | tri≈ _ refl _ = inj₂ (inj₁ refl)
  ... | tri> _ _ gt = inj₂ (inj₂ (offsets gt))

  inBlock : ∀ a h b h′ b′ →
    ⟨ a , h , b ⟩ ≺ ⟨ a , h′ , b′ ⟩ ⊎ ⟨ a , h , b ⟩ ≡ ⟨ a , h′ , b′ ⟩ ⊎ ⟨ a , h′ , b′ ⟩ ≺ ⟨ a , h , b ⟩
  inBlock a false b true b′ = inj₁ tiers
  inBlock a true b false b′ = inj₂ (inj₂ tiers)
  inBlock a false b false b′ = inTier a false b b′
  inBlock a true b true b′ = inTier a true b b′

compare : ∀ k l → k ≺ l ⊎ k ≡ l ⊎ l ≺ k
compare ⟨ a , h , b ⟩ ⟨ a′ , h′ , b′ ⟩ with <-cmp a a′
... | tri< lt _ _ = inj₁ (blocks lt)
... | tri≈ _ refl _ = inBlock a h b h′ b′
... | tri> _ _ gt = inj₂ (inj₂ (blocks gt))

_≺?_ : ∀ k l → Dec (k ≺ l)
k ≺? l with compare k l
... | inj₁ lt = yes lt
... | inj₂ (inj₁ refl) = no ≺-irrefl
... | inj₂ (inj₂ gt) = no λ lt → ≺-irrefl (≺-trans lt gt)

private
  module Within (a : ℕ) (lower : ∀ {a′} → a′ ℕ.< a → ∀ h b → Acc _≺_ ⟨ a′ , h , b ⟩) where
    low : ∀ b → Acc ℕ._<_ b → Acc _≺_ ⟨ a , false , b ⟩
    low b (acc rs) = acc λ { (blocks lt) → lower lt _ _ ; (offsets lt) → low _ (rs lt) }

    high : ∀ b → Acc ℕ._<_ b → Acc _≺_ ⟨ a , true , b ⟩
    high b (acc rs) = acc λ
      { (blocks lt) → lower lt _ _ ; tiers → low _ (<-wellFounded _) ; (offsets lt) → high _ (rs lt) }

  every : ∀ a → Acc ℕ._<_ a → ∀ h b → Acc _≺_ ⟨ a , h , b ⟩
  every a (acc rs) false b = Within.low a (λ lt → every _ (rs lt)) b (<-wellFounded b)
  every a (acc rs) true b = Within.high a (λ lt → every _ (rs lt)) b (<-wellFounded b)

≺-wellFounded : WellFounded _≺_
≺-wellFounded ⟨ a , h , b ⟩ = every a (<-wellFounded a) h b

-- Nothing lies between an offset and the next one.
adjacent : ∀ {a h b k} → ⟨ a , h , b ⟩ ≺ k → k ≺ ⟨ a , h , ℕ.suc b ⟩ → ⊥
adjacent (blocks lt) (blocks lt′) = <-asym lt lt′
adjacent (blocks lt) tiers = <-irrefl refl lt
adjacent (blocks lt) (offsets _) = <-irrefl refl lt
adjacent tiers (blocks lt) = <-irrefl refl lt
adjacent (offsets lt) (blocks lt′) = <-irrefl refl lt′
adjacent (offsets lt) (offsets lt′) = <-irrefl refl (≤-trans lt (≤-pred lt′))

-- Parities, and the other member of a pair.
bit : ℕ → Fin 2
bit ℕ.zero = zero
bit (ℕ.suc n) = flip (bit n)

mate : ℕ → ℕ
mate ℕ.zero = 1
mate (ℕ.suc ℕ.zero) = 0
mate (ℕ.suc (ℕ.suc b)) = ℕ.suc (ℕ.suc (mate b))

private
  flip-flip : ∀ c → flip (flip c) ≡ c
  flip-flip zero = refl
  flip-flip (suc zero) = refl

  bit-twice : ∀ b → bit (ℕ.suc (ℕ.suc b)) ≡ bit b
  bit-twice b = flip-flip (bit b)

mate-even : ∀ b → bit b ≡ zero → mate b ≡ ℕ.suc b
mate-even ℕ.zero _ = refl
mate-even (ℕ.suc ℕ.zero) ()
mate-even (ℕ.suc (ℕ.suc b)) eq = cong (λ n → ℕ.suc (ℕ.suc n)) (mate-even b (trans (sym (bit-twice b)) eq))

mate-odd : ∀ b → bit b ≡ suc zero → ℕ.suc (mate b) ≡ b
mate-odd ℕ.zero ()
mate-odd (ℕ.suc ℕ.zero) _ = refl
mate-odd (ℕ.suc (ℕ.suc b)) eq = cong (λ n → ℕ.suc (ℕ.suc n)) (mate-odd b (trans (sym (bit-twice b)) eq))

bit-mate : ∀ b → bit (mate b) ≡ flip (bit b)
bit-mate ℕ.zero = refl
bit-mate (ℕ.suc ℕ.zero) = refl
bit-mate (ℕ.suc (ℕ.suc b)) = trans (bit-twice (mate b)) (trans (bit-mate b) (cong flip (sym (bit-twice b))))

mate-bound : ∀ p b → b ℕ.< p * 2 → mate b ℕ.< p * 2
mate-bound ℕ.zero b ()
mate-bound (ℕ.suc p) ℕ.zero _ = s≤s (s≤s z≤n)
mate-bound (ℕ.suc p) (ℕ.suc ℕ.zero) _ = s≤s z≤n
mate-bound (ℕ.suc p) (ℕ.suc (ℕ.suc b)) (s≤s (s≤s lt)) = s≤s (s≤s (mate-bound p b lt))

mateKey : Key → Key
mateKey ⟨ a , h , b ⟩ = ⟨ a , h , mate b ⟩

-- An odd key has its mate immediately below, an even one immediately above.
belowMate : ∀ k → bit (offset k) ≡ suc zero → mateKey k ≺ k × (∀ l → mateKey k ≺ l → l ≺ k → ⊥)
belowMate ⟨ a , h , b ⟩ odd with mate-odd b odd
... | eq = subst (λ n → ⟨ a , h , mate b ⟩ ≺ ⟨ a , h , n ⟩) eq (offsets ≤-refl) ,
  λ l lo hi → adjacent lo (subst (λ n → l ≺ ⟨ a , h , n ⟩) (sym eq) hi)

aboveMate : ∀ k → bit (offset k) ≡ zero → k ≺ mateKey k × (∀ l → k ≺ l → l ≺ mateKey k → ⊥)
aboveMate ⟨ a , h , b ⟩ even with mate-even b even
... | eq = subst (λ n → ⟨ a , h , b ⟩ ≺ ⟨ a , h , n ⟩) (sym eq) (offsets ≤-refl) ,
  λ l lo hi → adjacent lo (subst (λ n → l ≺ ⟨ a , h , n ⟩) eq hi)

-- The order so far: codes below count have keys; start a is the first code
-- of the block inserted below block a, once done a.
record State : Set where
  constructor state
  field
    count : ℕ
    key : ℕ → Key
    start : ℕ → ℕ
    done : ℕ → Bool

open State

empty : State
empty = state 0 (λ _ → ⟨ 0 , true , 0 ⟩) (λ _ → 0) (λ _ → false)

extend : ℕ → (ℕ → Key) → (ℕ → Key) → ℕ → Key
extend n old new c with c ℕ.<? n
... | yes _ = old c
... | no _ = new c

extend-old : ∀ {n old new c} → c ℕ.< n → extend n old new c ≡ old c
extend-old {n} {c = c} lt with c ℕ.<? n
... | yes _ = refl
... | no ge = ⊥-elim (ge lt)

extend-new : ∀ {n old new c} → n ℕ.≤ c → extend n old new c ≡ new c
extend-new {n} {c = c} le with c ℕ.<? n
... | yes lt = ⊥-elim (<-irrefl refl (<-≤-trans lt le))
... | no _ = refl

update : {A : Set} → ℕ → A → (ℕ → A) → ℕ → A
update a x f c with a ℕ.≟ c
... | yes _ = x
... | no _ = f c

update-same : ∀ {A : Set} a (x : A) f → update a x f a ≡ x
update-same a x f with a ℕ.≟ a
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

update-other : ∀ {A : Set} {a c} (x : A) f → a ≢ c → update a x f c ≡ f c
update-other {a = a} {c} x f ne with a ℕ.≟ c
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

update-true : ∀ a {c} f → f c ≡ true → update a true f c ≡ true
update-true a {c} f eq with a ℕ.≟ c
... | yes _ = refl
... | no _ = eq

appended : ℕ → State → State
appended p s = state (count s + p * 2) (extend (count s) (key s) λ c → ⟨ count s , true , c ∸ count s ⟩)
  (start s) (done s)

Fresh : State → ℕ → Set
Fresh s a = a ℕ.< count s × done s a ≡ false

fresh? : ∀ s a → Dec (Fresh s a)
fresh? s a = (a ℕ.<? count s) ×? (done s a Boolₚ.≟ false)

inserted : ℕ → ℕ → State → State
inserted a n s = state (count s + n * 2) (extend (count s) (key s) λ c → ⟨ a , false , c ∸ count s ⟩)
  (update a (count s) (start s)) (update a true (done s))

-- An insertion below a block already given one, or not yet allocated, is ignored.
insert : ℕ → ℕ → State → State
insert a n s with fresh? s a
... | yes _ = inserted a n s
... | no _ = s

insert-cases : ∀ a n s → (Fresh s a × insert a n s ≡ inserted a n s) ⊎ insert a n s ≡ s
insert-cases a n s with fresh? s a
... | yes f = inj₁ (f , refl)
... | no _ = inj₂ refl

data Request : Set where
  above : ℕ → Request
  below : ℕ → ℕ → Request

apply : Request → State → State
apply (above p) = appended p
apply (below a n) = insert a n

applyAll : List Request → State → State
applyAll [] s = s
applyAll (r ∷ rs) s = applyAll rs (apply r s)

next : List Request → State → State
next rs s = appended 1 (applyAll rs s)

place : (ℕ → ℕ) → Key → ℕ
place st ⟨ a , true , b ⟩ = a + b
place st ⟨ a , false , b ⟩ = st a + b

-- What every state reached satisfies: a key gives its code back, inserted
-- keys belong to blocks marked done, keys come in pairs, a key's block is at
-- most its code.
record Good (s : State) : Set where
  field
    placed : ∀ {c} → c ℕ.< count s → place (start s) (key s c) ≡ c
    marked : ∀ {c a b} → c ℕ.< count s → key s c ≡ ⟨ a , false , b ⟩ → done s a ≡ true
    paired : ∀ {c} → c ℕ.< count s → ∃ λ c′ → c′ ℕ.< count s × key s c′ ≡ mateKey (key s c)
    first : ∀ {c} → c ℕ.< count s → block (key s c) ℕ.≤ c

-- From one state to a later one: old keys and marks are kept, and a new code
-- is appended above every old block or inserted below a block newly marked.
record Grows (s s′ : State) : Set where
  field
    more : count s ℕ.≤ count s′
    kept : ∀ {c} → c ℕ.< count s → key s′ c ≡ key s c
    stays : ∀ {a} → done s a ≡ true → done s′ a ≡ true
    new : ∀ {c} → count s ℕ.≤ c → c ℕ.< count s′ →
      (count s ℕ.≤ block (key s′ c) × tier (key s′ c) ≡ true) ⊎
      (∃ λ a → ∃ λ b → key s′ c ≡ ⟨ a , false , b ⟩ × done s a ≡ false × done s′ a ≡ true)

open Good
open Grows

private
  notTrue : ∀ {b} → (b ≡ true → ⊥) → b ≡ false
  notTrue {false} _ = refl
  notTrue {true} not = ⊥-elim (not refl)

  falseNotTrue : ∀ {b} → b ≡ false → b ≡ true → ⊥
  falseNotTrue refl ()

  fresh-split : ∀ n {c m} → c ℕ.< n + m → c ℕ.< n ⊎ (n ℕ.≤ c × c ∸ n ℕ.< m)
  fresh-split n {c} {m} lt with c ℕ.<? n
  ... | yes l = inj₁ l
  ... | no ge = inj₂ (≮⇒≥ ge , subst (c ∸ n ℕ.<_) (m+n∸m≡n n m) (∸-monoˡ-< lt (≮⇒≥ ge)))

  inBlockOf : ∀ n p b → b ℕ.< p * 2 → n + b ℕ.< n + p * 2
  inBlockOf n p b lt = +-monoʳ-< n lt

  backTo : ∀ n b → (n + b) ∸ n ≡ b
  backTo = m+n∸m≡n

grows-refl : ∀ s → Grows s s
grows-refl s = record
  { more = ≤-refl ; kept = λ _ → refl ; stays = λ eq → eq
  ; new = λ le lt → ⊥-elim (<-irrefl refl (<-≤-trans lt le)) }

grows-trans : ∀ {s s′ s″} → Grows s s′ → Grows s′ s″ → Grows s s″
grows-trans {s} {s′} {s″} g h = record
  { more = ≤-trans (more g) (more h)
  ; kept = λ lt → trans (kept h (<-≤-trans lt (more g))) (kept g lt)
  ; stays = λ eq → stays h (stays g eq)
  ; new = news }
  where
    news : ∀ {c} → count s ℕ.≤ c → c ℕ.< count s″ →
      (count s ℕ.≤ block (key s″ c) × tier (key s″ c) ≡ true) ⊎
      (∃ λ a → ∃ λ b → key s″ c ≡ ⟨ a , false , b ⟩ × done s a ≡ false × done s″ a ≡ true)
    news {c} le lt with c ℕ.<? count s′
    ... | yes l with new g le l | kept h l
    ...   | inj₁ (b , t) | k = inj₁ (subst (λ x → count s ℕ.≤ block x × tier x ≡ true) (sym k) (b , t))
    ...   | inj₂ (a , b , eq , f , tr) | k = inj₂ (a , b , trans k eq , f , stays h tr)
    news {c} le lt | no ge with new h (≮⇒≥ ge) lt
    ... | inj₁ (b , t) = inj₁ (≤-trans (more g) b , t)
    ... | inj₂ (a , b , eq , f , tr) = inj₂ (a , b , eq , notTrue (λ t → falseNotTrue f (stays g t)) , tr)

appended-grows : ∀ p s → Grows s (appended p s)
appended-grows p s = record
  { more = m≤m+n (count s) (p * 2)
  ; kept = extend-old
  ; stays = λ eq → eq
  ; new = λ le _ → inj₁ (subst (λ x → count s ℕ.≤ block x × tier x ≡ true) (sym (extend-new le)) (≤-refl , refl)) }

appended-good : ∀ p s → Good s → Good (appended p s)
appended-good p s g = record { placed = placed′ ; marked = marked′ ; paired = paired′ ; first = first′ }
  where
    n = count s
    s′ = appended p s
    placed′ : ∀ {c} → c ℕ.< count s′ → place (start s′) (key s′ c) ≡ c
    placed′ {c} lt with fresh-split n lt
    ... | inj₁ l = trans (cong (place (start s)) (extend-old l)) (placed g l)
    ... | inj₂ (le , _) = trans (cong (place (start s)) (extend-new le)) (m+[n∸m]≡n le)

    marked′ : ∀ {c a b} → c ℕ.< count s′ → key s′ c ≡ ⟨ a , false , b ⟩ → done s′ a ≡ true
    marked′ {c} lt eq with fresh-split n lt
    ... | inj₁ l = marked g l (trans (sym (extend-old l)) eq)
    ... | inj₂ (le , _) with trans (sym (extend-new le)) eq
    ...   | ()

    paired′ : ∀ {c} → c ℕ.< count s′ → ∃ λ c′ → c′ ℕ.< count s′ × key s′ c′ ≡ mateKey (key s′ c)
    paired′ {c} lt with fresh-split n lt
    ... | inj₁ l with paired g l
    ...   | c′ , l′ , eq = c′ , ℕₚ.<-≤-trans l′ (m≤m+n n (p * 2)) ,
            trans (extend-old l′) (trans eq (cong mateKey (sym (extend-old l))))
    paired′ {c} lt | inj₂ (le , inside) =
      n + mate (c ∸ n) , inBlockOf n p _ (mate-bound p _ inside) ,
      trans (extend-new (m≤m+n n _)) (trans (cong (λ x → ⟨ n , true , x ⟩) (backTo n _))
        (cong mateKey (sym (extend-new le))))

    first′ : ∀ {c} → c ℕ.< count s′ → block (key s′ c) ℕ.≤ c
    first′ {c} lt with fresh-split n lt
    ... | inj₁ l = subst (λ x → block x ℕ.≤ c) (sym (extend-old l)) (first g l)
    ... | inj₂ (le , _) = subst (λ x → block x ℕ.≤ c) (sym (extend-new le)) le

inserted-grows : ∀ a m s → Fresh s a → Grows s (inserted a m s)
inserted-grows a m s (_ , f) = record
  { more = m≤m+n (count s) (m * 2)
  ; kept = extend-old
  ; stays = λ eq → update-true a (done s) eq
  ; new = λ le _ → inj₂ (a , _ , extend-new le , f , update-same a true (done s)) }

inserted-good : ∀ a m s → Fresh s a → Good s → Good (inserted a m s)
inserted-good a m s (lower , f) g = record { placed = placed′ ; marked = marked′ ; paired = paired′ ; first = first′ }
  where
    n = count s
    s′ = inserted a m s

    startKept : ∀ {c} → c ℕ.< n → place (start s′) (key s c) ≡ place (start s) (key s c)
    startKept {c} l with key s c in eq
    ... | ⟨ a′ , true , b ⟩ = refl
    ... | ⟨ a′ , false , b ⟩ = cong (_+ b) (update-other n (start s) differ)
      where
        differ : a ≢ a′
        differ refl = falseNotTrue f (marked g l eq)

    placed′ : ∀ {c} → c ℕ.< count s′ → place (start s′) (key s′ c) ≡ c
    placed′ {c} lt with fresh-split n lt
    ... | inj₁ l = trans (cong (place (start s′)) (extend-old l)) (trans (startKept l) (placed g l))
    ... | inj₂ (le , _) = trans (cong (place (start s′)) (extend-new le))
      (trans (cong (_+ (c ∸ n)) (update-same a n (start s))) (m+[n∸m]≡n le))

    marked′ : ∀ {c a′ b} → c ℕ.< count s′ → key s′ c ≡ ⟨ a′ , false , b ⟩ → done s′ a′ ≡ true
    marked′ {c} lt eq with fresh-split n lt
    ... | inj₁ l = update-true a (done s) (marked g l (trans (sym (extend-old l)) eq))
    ... | inj₂ (le , _) with trans (sym (extend-new le)) eq
    ...   | refl = update-same a true (done s)

    paired′ : ∀ {c} → c ℕ.< count s′ → ∃ λ c′ → c′ ℕ.< count s′ × key s′ c′ ≡ mateKey (key s′ c)
    paired′ {c} lt with fresh-split n lt
    ... | inj₁ l with paired g l
    ...   | c′ , l′ , eq = c′ , ℕₚ.<-≤-trans l′ (m≤m+n n (m * 2)) ,
            trans (extend-old l′) (trans eq (cong mateKey (sym (extend-old l))))
    paired′ {c} lt | inj₂ (le , inside) =
      n + mate (c ∸ n) , inBlockOf n m _ (mate-bound m _ inside) ,
      trans (extend-new (m≤m+n n _)) (trans (cong (λ x → ⟨ a , false , x ⟩) (backTo n _))
        (cong mateKey (sym (extend-new le))))

    first′ : ∀ {c} → c ℕ.< count s′ → block (key s′ c) ℕ.≤ c
    first′ {c} lt with fresh-split n lt
    ... | inj₁ l = subst (λ x → block x ℕ.≤ c) (sym (extend-old l)) (first g l)
    ... | inj₂ (le , _) = subst (λ x → block x ℕ.≤ c) (sym (extend-new le)) (≤-trans (ℕₚ.<⇒≤ lower) le)

apply-grows : ∀ r s → Grows s (apply r s)
apply-grows (above p) s = appended-grows p s
apply-grows (below a m) s with insert-cases a m s
... | inj₁ (f , eq) = subst (Grows s) (sym eq) (inserted-grows a m s f)
... | inj₂ eq = subst (Grows s) (sym eq) (grows-refl s)

apply-good : ∀ r s → Good s → Good (apply r s)
apply-good (above p) s g = appended-good p s g
apply-good (below a m) s g with insert-cases a m s
... | inj₁ (f , eq) = subst Good (sym eq) (inserted-good a m s f g)
... | inj₂ eq = subst Good (sym eq) g

applyAll-grows : ∀ rs s → Grows s (applyAll rs s)
applyAll-grows [] s = grows-refl s
applyAll-grows (r ∷ rs) s = grows-trans (apply-grows r s) (applyAll-grows rs (apply r s))

applyAll-good : ∀ rs s → Good s → Good (applyAll rs s)
applyAll-good [] s g = g
applyAll-good (r ∷ rs) s g = applyAll-good rs (apply r s) (apply-good r s g)

empty-good : Good empty
empty-good = record { placed = λ () ; marked = λ () ; paired = λ () ; first = λ () }

Targets : ℕ → Request → Set
Targets a (above _) = ⊥
Targets a (below a′ _) = a′ ≡ a

-- Only the target of an insertion request becomes marked.
marks : ∀ rs s {a} → done s a ≡ false → done (applyAll rs s) a ≡ true → Any (Targets a) rs
marks [] s f t = ⊥-elim (falseNotTrue f t)
marks (above p ∷ rs) s f t = there (marks rs (appended p s) f t)
marks (below a′ n ∷ rs) s {a} f t with a′ ℕ.≟ a
... | yes eq = here eq
... | no ne = there (marks rs (insert a′ n s) still t)
  where
    still : done (insert a′ n s) a ≡ false
    still with insert-cases a′ n s
    ... | inj₁ (_ , eq) = trans (cong (λ x → done x a) eq) (trans (update-other true (done s) ne) f)
    ... | inj₂ eq = trans (cong (λ x → done x a) eq) f

-- The order built from a stream of requests, one list per stage.
module Built (requests : ℕ → List Request) where
  history : ℕ → State
  history ℕ.zero = empty
  history (ℕ.suc t) = next (requests t) (history t)

  good : ∀ t → Good (history t)
  good ℕ.zero = empty-good
  good (ℕ.suc t) = appended-good 1 _ (applyAll-good (requests t) (history t) (good t))

  grows : ∀ t → Grows (history t) (history (ℕ.suc t))
  grows t = grows-trans (applyAll-grows (requests t) (history t)) (appended-grows 1 _)

  grows* : ∀ {s t} → s ℕ.≤ t → Grows (history s) (history t)
  grows* {s} {t} le with ℕₚ.m≤n⇒m<n∨m≡n le
  ... | inj₂ refl = grows-refl _
  ... | inj₁ (s≤s {n = t′} lt) = grows-trans (grows* lt) (grows t′)

  counted : ∀ t → t * 2 ℕ.≤ count (history t)
  counted ℕ.zero = z≤n
  counted (ℕ.suc t) = subst (ℕ._≤ count (history (ℕ.suc t))) (ℕₚ.+-comm (t * 2) 2)
    (ℕₚ.+-mono-≤ (≤-trans (counted t) (more (applyAll-grows (requests t) (history t)))) ≤-refl)

  allocated : ∀ c → c ℕ.< count (history (ℕ.suc c))
  allocated c = <-≤-trans (s≤s (≤-trans (ℕₚ.m≤m*n c 2) (n≤1+n _))) (counted (ℕ.suc c))

  -- The key of a code, fixed when it is allocated.
  keyOf : ℕ → Key
  keyOf c = key (history (ℕ.suc c)) c

  final : ∀ t {c} → c ℕ.< count (history t) → key (history t) c ≡ keyOf c
  final t {c} lt with ≤-total t (ℕ.suc c)
  ... | inj₁ le = sym (kept (grows* le) lt)
  ... | inj₂ le = kept (grows* le) (allocated c)

  injective : ∀ {c c′} → keyOf c ≡ keyOf c′ → c ≡ c′
  injective {c} {c′} eq = trans (sym (placed (good t) inC)) (trans same (placed (good t) inC′))
    where
      t = ℕ.suc (c ⊔ c′)
      bound : ∀ {x} → x ℕ.≤ c ⊔ c′ → x ℕ.< count (history t)
      bound le = <-≤-trans (s≤s le) (≤-trans (ℕₚ.m≤m*n _ 2) (counted t))
      inC = bound (m≤m⊔n c c′)
      inC′ = bound (m≤n⊔m c c′)
      same : place (start (history t)) (key (history t) c) ≡ place (start (history t)) (key (history t) c′)
      same = cong (place (start (history t))) (trans (final t inC) (trans eq (sym (final t inC′))))

  mated : ∀ c → ∃ λ c′ → keyOf c′ ≡ mateKey (keyOf c)
  mated c with paired (good (ℕ.suc c)) (allocated c)
  ... | c′ , lt , eq = c′ , trans (sym (final (ℕ.suc c) lt)) eq

  blockBelow : ∀ c → block (keyOf c) ℕ.≤ c
  blockBelow c = first (good (ℕ.suc c)) (allocated c)

  _<_ : ℕ → ℕ → Set
  c < c′ = keyOf c ≺ keyOf c′

  colour : ℕ → Fin 2
  colour c = bit (offset (keyOf c))

  trichotomous : ∀ r q → r < q ⊎ r ≡ q ⊎ q < r
  trichotomous r q with compare (keyOf r) (keyOf q)
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ eq) = inj₂ (inj₁ (injective eq))
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)

  wellFounded : WellFounded _<_
  wellFounded c = along (≺-wellFounded (keyOf c))
    where
      along : ∀ {c} → Acc _≺_ (keyOf c) → Acc _<_ c
      along (acc rs) = acc λ lt → along (rs lt)

  private
    colourMate : ∀ c c′ → keyOf c′ ≡ mateKey (keyOf c) → colour c′ ≡ flip (colour c)
    colourMate c c′ eq with keyOf c
    ... | ⟨ a , h , b ⟩ = trans (cong (λ k → bit (offset k)) eq) (bit-mate b)

  limit : ∀ q → (∀ r → r < q → ∃ λ s → r < s × s < q) → colour q ≡ zero
  limit q dense with colour q in eq
  ... | zero = refl
  ... | suc zero with mated q
  ...   | c′ , m with belowMate (keyOf q) eq
  ...     | lower , gap with dense c′ (subst (_≺ keyOf q) (sym m) lower)
  ...       | s , lo , hi = ⊥-elim (gap (keyOf s) (subst (_≺ keyOf s) m lo) hi)

  successor : ∀ r q → r < q → (∀ s → r < s → s < q → ⊥) → colour q ≡ flip (colour r)
  successor r q lt between with colour q in eq
  ... | suc zero with mated q
  ...   | c′ , m with belowMate (keyOf q) eq
  ...     | lower , gap with compare (keyOf r) (keyOf c′)
  ...       | inj₁ rc = ⊥-elim (between c′ rc (subst (_≺ keyOf q) (sym m) lower))
  ...       | inj₂ (inj₂ cr) = ⊥-elim (gap (keyOf r) (subst (_≺ keyOf r) m cr) lt)
  ...       | inj₂ (inj₁ same) = sym (trans (cong flip (trans (cong colour (injective same))
    (colourMate q c′ m))) (trans (flip-flip (colour q)) eq))
  successor r q lt between | zero with colour r in er
  ... | suc zero = refl
  ... | zero with mated r
  ...   | c′ , m with aboveMate (keyOf r) er
  ...     | up , gap with compare (keyOf c′) (keyOf q)
  ...       | inj₁ cq = ⊥-elim (between c′ (subst (keyOf r ≺_) (sym m) up) cq)
  ...       | inj₂ (inj₂ qc) = ⊥-elim (gap (keyOf q) lt (subst (keyOf q ≺_) m qc))
  ...       | inj₂ (inj₁ same)
    with trans (sym (trans (cong colour (injective same)) eq)) (trans (colourMate r c′ m) (cong flip er))
  ...         | ()

  -- The pair appended at the end of stage suc c lies above c.
  higher : ∀ c → ∃ λ q → c < q
  higher c = n , subst (keyOf c ≺_) (final (ℕ.suc t) placedHere)
    (subst (keyOf c ≺_) (sym keyHere) (byBlock (≤-<-trans (blockBelow c) cBelow)))
    where
      t = ℕ.suc c
      before = applyAll (requests t) (history t)
      n = count before
      cBelow : c ℕ.< n
      cBelow = <-≤-trans (s≤s (≤-trans (ℕₚ.m≤m*n c 2) (n≤1+n _)))
        (≤-trans (counted t) (more (applyAll-grows (requests t) (history t))))
      placedHere : n ℕ.< count (history (ℕ.suc t))
      placedHere = ℕₚ.m<m+n n (s≤s z≤n)
      keyHere : key (history (ℕ.suc t)) n ≡ ⟨ n , true , 0 ⟩
      keyHere = trans (extend-new {n} {key before} {λ c → ⟨ n , true , c ∸ n ⟩} ≤-refl)
        (cong (λ x → ⟨ n , true , x ⟩) (n∸n≡0 n))

  presentation : Presentation
  presentation = record
    { Rank = ℕ
    ; _<_ = _<_
    ; _<?_ = λ r q → keyOf r ≺? keyOf q
    ; irreflexive = ≺-irrefl
    ; transitive = ≺-trans
    ; trichotomous = trichotomous
    ; wellFounded = wellFounded
    ; colour = colour
    ; top = zero
    ; limit = limit
    ; successor = successor
    ; unbounded = λ _ → refl
    ; greatest = λ m all → ⊥-elim (noTop m all)
    ; decode = just
    ; encode = λ r → r
    ; decoded = λ _ → refl
    }
    where
      noTop : ∀ m → (∀ r → r < m ⊎ r ≡ m) → ⊥
      noTop m all with higher m
      ... | q , mq with all q
      ...   | inj₁ qm = ≺-irrefl (≺-trans mq qm)
      ...   | inj₂ refl = ≺-irrefl mq

  -- Each block is either marked by a stage or never.
  Settled : ℕ → ℕ → Set
  Settled T a = done (history T) a ≡ true ⊎ (∀ t → done (history t) a ≡ false)

  settled-later : ∀ {T T′ a} → T ℕ.≤ T′ → Settled T a → Settled T′ a
  settled-later le (inj₁ eq) = inj₁ (stays (grows* le) eq)
  settled-later le (inj₂ never) = inj₂ never

  settled-one : ∀ a → ¬ ¬ ∃ λ T → Settled T a
  settled-one a k = k (0 , inj₂ λ t → notTrue λ eq → k (t , inj₁ eq))

  settled-all : ∀ a → ¬ ¬ ∃ λ T → ∀ a′ → a′ ℕ.≤ a → Settled T a′
  settled-all ℕ.zero k = settled-one 0 λ { (T , s) → k (T , λ { a′ z≤n → s }) }
  settled-all (ℕ.suc a) k = settled-all a λ { (T₁ , s₁) → settled-one (ℕ.suc a) λ { (T₂ , s₂) →
    k (T₁ ⊔ T₂ , λ a′ le → both T₁ T₂ s₁ s₂ a′ le) } }
    where
      both : ∀ T₁ T₂ → (∀ a′ → a′ ℕ.≤ a → Settled T₁ a′) → Settled T₂ (ℕ.suc a) →
        ∀ a′ → a′ ℕ.≤ ℕ.suc a → Settled (T₁ ⊔ T₂) a′
      both T₁ T₂ s₁ s₂ a′ le with ℕₚ.m≤n⇒m<n∨m≡n le
      ... | inj₁ (s≤s l) = settled-later (m≤m⊔n T₁ T₂) (s₁ a′ l)
      ... | inj₂ refl = settled-later (m≤n⊔m T₁ T₂) s₂

  private
    cross : (f : ℕ → ℕ) → ∀ q k → f 0 ℕ.≤ q → q ℕ.< f k → ∃ λ t → f t ℕ.≤ q × q ℕ.< f (ℕ.suc t)
    cross f q ℕ.zero le lt = ⊥-elim (<-irrefl refl (<-≤-trans lt le))
    cross f q (ℕ.suc k) le lt with q ℕ.<? f k
    ... | yes l = cross f q k le l
    ... | no ge = k , ≮⇒≥ ge , lt

  stageOf : ∀ q → ∃ λ t → count (history t) ℕ.≤ q × q ℕ.< count (history (ℕ.suc t))
  stageOf q = cross (λ t → count (history t)) q (ℕ.suc q) z≤n (allocated q)

  -- A code allocated at stage t is appended above every block before it, or
  -- inserted below a block that an insertion request of stage t targets.
  newCode : ∀ t {q} → count (history t) ℕ.≤ q → q ℕ.< count (history (ℕ.suc t)) →
    count (history t) ℕ.≤ block (keyOf q) ⊎ Any (Targets (block (keyOf q))) (requests t)
  newCode t {q} lo hi with new (grows t) lo hi
  ... | inj₁ (le , _) = inj₁ (subst (λ k → count (history t) ℕ.≤ block k) (final (ℕ.suc t) hi) le)
  ... | inj₂ (a , b , eq , f , tr) = inj₂ (subst (λ x → Any (Targets x) (requests t))
    (cong block (trans (sym eq) (final (ℕ.suc t) hi))) (marks (requests t) (history t) f tr))

  -- Under double negation the ranks below any rank are listed.
  finitelyBelow : ∀ r → ¬ ¬ ∃ λ (l : List ℕ) → ∀ q → q < r → q ∈ l
  finitelyBelow r k = settled-all a λ { (T , s) → k (upTo (count (history (T ⊔ ℕ.suc a))) ,
    λ q lt → ∈-upTo⁺ (inside T s q lt)) }
    where
      a = block (keyOf r)

      inside : ∀ T → (∀ a′ → a′ ℕ.≤ a → Settled T a′) → ∀ q → q < r → q ℕ.< count (history (T ⊔ ℕ.suc a))
      inside T s q lt with q ℕ.<? count (history (T ⊔ ℕ.suc a))
      ... | yes l = l
      ... | no ge with stageOf q
      ...   | t , lo , hi = ⊥-elim (refute (new (grows t) lo hi))
        where
          T′ = T ⊔ ℕ.suc a
          late : T′ ℕ.≤ t
          late with T′ ℕ.≤? t
          ... | yes le = le
          ... | no gt = ⊥-elim (ge (<-≤-trans hi (more (grows* (ℕₚ.≰⇒> gt)))))
          qBlock : block (keyOf q) ℕ.≤ a
          qBlock = ≺-block lt
          big : ℕ.suc a ℕ.≤ count (history t)
          big = ≤-trans (m≤n⊔m T (ℕ.suc a))
            (≤-trans (ℕₚ.m≤m*n T′ 2) (≤-trans (counted T′) (more (grows* late))))
          refute : (count (history t) ℕ.≤ block (key (history (ℕ.suc t)) q) ×
              tier (key (history (ℕ.suc t)) q) ≡ true) ⊎
            (∃ λ a′ → ∃ λ b → key (history (ℕ.suc t)) q ≡ ⟨ a′ , false , b ⟩ ×
              done (history t) a′ ≡ false × done (history (ℕ.suc t)) a′ ≡ true) → ⊥
          refute (inj₁ (le , _)) = <-irrefl refl
            (≤-trans big (≤-trans (subst (λ k → count (history t) ℕ.≤ block k) (final (ℕ.suc t) hi) le) qBlock))
          refute (inj₂ (a′ , b , eq , f , tr)) with s a′ (subst (ℕ._≤ a) (cong block (trans (sym (final (ℕ.suc t) hi)) eq)) qBlock)
          ... | inj₁ marked = falseNotTrue f (stays (grows* (≤-trans (m≤m⊔n T (ℕ.suc a)) late)) marked)
          ... | inj₂ never = falseNotTrue (never (ℕ.suc t)) tr
