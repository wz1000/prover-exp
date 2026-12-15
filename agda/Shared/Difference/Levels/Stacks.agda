{-# OPTIONS --safe #-}

-- Stacks of blocks as presentations with a normal form. A stack lists labels
-- from the highest block down, each of a kind, a singleton or a power block;
-- a rank is a rank of the blocks below or one of the highest block. The
-- parity laws hold when no singleton lies below a power block. The ranks are
-- those of the block code of Powers built from the same blocks, so the maps of
-- the normal form are identities, and the slot of a rank is its block and the
-- parity of a power block. Codes are read by the diagonal enumeration: a first
-- component 0 picks the highest block, any other the blocks below.
open import Shared.Difference.Levels.Powers

module Shared.Difference.Levels.Stacks {X : Set} (kind : X → Kind) where

open import Shared.Difference.Levels.Presentation
import Shared.Difference.Levels.Form as Form
open import Shared.Difference.Levels.Search using (module Searches)
open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

data Ranks : List X → Set where
  inj₁ : ∀ {e T} → Ranks T → Ranks (e ∷ T)
  inj₂ : ∀ {e T} → Slot (kind e) → Ranks (e ∷ T)

highInjective : ∀ {e T} {a b : Slot (kind e)} → _≡_ {A = Ranks (e ∷ T)} (inj₂ a) (inj₂ b) → a ≡ b
highInjective refl = refl

IsOne Powered : Kind → Set
IsOne one = ⊤
IsOne (power _) = ⊥
Powered one = ⊥
Powered (power _) = ⊤

-- The parity of the ordinal a block adds to one of parity p.
beyond : Kind → Fin 2 → Fin 2
beyond one p = flip p
beyond (power _) _ = zero

parityOf : List X → Fin 2
parityOf [] = zero
parityOf (e ∷ T) = beyond (kind e) (parityOf T)

-- No singleton below a power block.
Fine : List X → Set
Fine [] = ⊤
Fine (e ∷ []) = ⊤
Fine (e ∷ e′ ∷ T) = (Powered (kind e) → Powered (kind e′)) × Fine (e′ ∷ T)

private
  someSlot : (k : Kind) → Slot k
  someSlot one = tt
  someSlot (power P) = Power.nought P

  withinIrrefl : (k : Kind) {v : Slot k} → Within k v v → ⊥
  withinIrrefl one ()
  withinIrrefl (power P) = Power.irreflexive P

  withinTrans : (k : Kind) {u v w : Slot k} → Within k u v → Within k v w → Within k u w
  withinTrans one ()
  withinTrans (power P) = Power.transitive P

  withinCmp : (k : Kind) (v w : Slot k) → Within k v w ⊎ v ≡ w ⊎ Within k w v
  withinCmp one tt tt = inj₂ (inj₁ refl)
  withinCmp (power P) = Power.trichotomous P

  withinAcc : (k : Kind) (v : Slot k) → Acc (Within k) v
  withinAcc one _ = acc λ ()
  withinAcc (power P) = Power.accessible P

module Order where
  infix 4 _≺_
  _≺_ : ∀ {T} → Ranks T → Ranks T → Set
  _≺_ {e ∷ T} (inj₁ r) (inj₁ q) = r ≺ q
  _≺_ {e ∷ T} (inj₁ _) (inj₂ _) = ⊤
  _≺_ {e ∷ T} (inj₂ _) (inj₁ _) = ⊥
  _≺_ {e ∷ T} (inj₂ v) (inj₂ w) = Within (kind e) v w

  colour : ∀ {T} → Ranks T → Fin 2
  colour {e ∷ T} (inj₁ r) = colour r
  colour {e ∷ T} (inj₂ v) = hue (kind e) (parityOf T) v

  _≺?_ : ∀ {T} (r q : Ranks T) → Dec (r ≺ q)
  _≺?_ {e ∷ T} (inj₁ r) (inj₁ q) = r ≺? q
  _≺?_ {e ∷ T} (inj₁ _) (inj₂ _) = yes tt
  _≺?_ {e ∷ T} (inj₂ _) (inj₁ _) = no λ ()
  _≺?_ {e ∷ T} (inj₂ v) (inj₂ w) = within? (kind e) v w

  irreflexive : ∀ {T} {r : Ranks T} → r ≺ r → ⊥
  irreflexive {e ∷ T} {inj₁ r} lt = irreflexive {T} {r} lt
  irreflexive {e ∷ T} {inj₂ v} lt = withinIrrefl (kind e) lt

  transitive : ∀ {T} {r q s : Ranks T} → r ≺ q → q ≺ s → r ≺ s
  transitive {e ∷ T} {inj₁ a} {inj₁ b} {inj₁ c} x y = transitive {T} {a} {b} {c} x y
  transitive {e ∷ T} {inj₁ _} {inj₁ _} {inj₂ _} _ _ = tt
  transitive {e ∷ T} {inj₁ _} {inj₂ _} {inj₂ _} _ _ = tt
  transitive {e ∷ T} {inj₁ _} {inj₂ _} {inj₁ _} _ ()
  transitive {e ∷ T} {inj₂ _} {inj₁ _} {_} ()
  transitive {e ∷ T} {inj₂ _} {inj₂ _} {inj₂ _} x y = withinTrans (kind e) x y
  transitive {e ∷ T} {inj₂ _} {inj₂ _} {inj₁ _} _ ()

  trichotomous : ∀ {T} (r q : Ranks T) → r ≺ q ⊎ r ≡ q ⊎ q ≺ r
  trichotomous {e ∷ T} (inj₁ r) (inj₁ q) with trichotomous r q
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)
  trichotomous {e ∷ T} (inj₁ _) (inj₂ _) = inj₁ tt
  trichotomous {e ∷ T} (inj₂ _) (inj₁ _) = inj₂ (inj₂ tt)
  trichotomous {e ∷ T} (inj₂ v) (inj₂ w) with withinCmp (kind e) v w
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)

  lifted : ∀ {e T} (r : Ranks T) → Acc _≺_ r → Acc (_≺_ {e ∷ T}) (inj₁ r)
  lifted r (acc down) = acc λ { {inj₁ q} lt → lifted q (down lt) }

  accessible : ∀ {T} (r : Ranks T) → Acc _≺_ r
  accessible {e ∷ T} (inj₁ r) = lifted r (accessible r)
  accessible {e ∷ T} (inj₂ v) = upper v (withinAcc (kind e) v)
    where
      upper : ∀ v → Acc (Within (kind e)) v → Acc (_≺_ {e ∷ T}) (inj₂ v)
      upper v (acc down) = acc λ
        { {inj₁ q} _ → lifted q (accessible q)
        ; {inj₂ w} lt → upper w (down lt) }

  -- The top of a stack: a greatest rank exactly when the highest block is a singleton.
  Top : List X → Set
  Top [] = ⊥
  Top (e ∷ _) = IsOne (kind e)

  above : ∀ {T} → ¬ Top T → (r : Ranks T) → ∃ λ q → r ≺ q
  above {e ∷ T} nt (inj₁ _) = inj₂ (start (kind e) nt) , tt
    where
      start : (k : Kind) → ¬ IsOne k → Slot k
      start one nt = ⊥-elim (nt tt)
      start (power P) _ = Power.nought P
  above {e ∷ T} nt (inj₂ v) = let w , lt = further (kind e) nt v in inj₂ w , lt
    where
      further : (k : Kind) → ¬ IsOne k → (v : Slot k) → ∃ λ w → Within k v w
      further one nt _ = ⊥-elim (nt tt)
      further (power P) _ v = Power.step P v , Power.stepped P v

  theOne : (k : Kind) → IsOne k → Slot k
  theOne one _ = tt

  topRank : ∀ {T} → Top T → Ranks T
  topRank {e ∷ T} t = inj₂ (theOne (kind e) t)

  isTop : ∀ {T} (t : Top T) (r : Ranks T) → r ≺ topRank t ⊎ r ≡ topRank t
  isTop {e ∷ T} t (inj₁ _) = inj₁ tt
  isTop {e ∷ T} t (inj₂ v) = inj₂ (cong inj₂ (only (kind e) t v))
    where
      only : (k : Kind) (t : IsOne k) (v : Slot k) → v ≡ theOne k t
      only one _ tt = refl

  top? : ∀ T → Top T ⊎ ¬ Top T
  top? [] = inj₂ λ ()
  top? (e ∷ T) = oneOrNot (kind e)
    where
      oneOrNot : (k : Kind) → IsOne k ⊎ ¬ IsOne k
      oneOrNot one = inj₁ tt
      oneOrNot (power _) = inj₂ λ ()

  colourTop : ∀ {T} (t : Top T) → flip (colour {T} (topRank {T} t)) ≡ parityOf T
  colourTop {e ∷ T} t = flipped (kind e) t
    where
      flipped : (k : Kind) (t : IsOne k) → flip (hue k (parityOf T) (theOne k t)) ≡ beyond k (parityOf T)
      flipped one _ = refl

  module Laws where
    unbounded : ∀ {T} → (∀ (r : Ranks T) → ∃ λ q → r ≺ q) → parityOf T ≡ zero
    unbounded {[]} _ = refl
    unbounded {e ∷ T} up = beyondUp (kind e) (λ v → inner v (up (inj₂ v)))
      where
        inner : ∀ v → (∃ λ q → inj₂ v ≺ q) → ∃ λ w → Within (kind e) v w
        inner v (inj₂ w , lt) = w , lt

        beyondUp : (k : Kind) → (∀ v → ∃ λ w → Within k v w) → beyond k (parityOf T) ≡ zero
        beyondUp one up with up tt
        ... | _ , ()
        beyondUp (power _) _ = refl

    limit : ∀ {T} (q : Ranks T) → (∀ r → r ≺ q → ∃ λ s → r ≺ s × s ≺ q) → colour q ≡ zero
    limit {e ∷ T} (inj₁ q) dense = limit q λ r lt → lowerOf (dense (inj₁ r) lt)
      where
        lowerOf : ∀ {r} → (∃ λ s → inj₁ r ≺ s × s ≺ inj₁ q) → ∃ λ s → r ≺ s × s ≺ q
        lowerOf (inj₁ s , x , y) = s , x , y
        lowerOf (inj₂ _ , _ , ())
    limit {e ∷ T} (inj₂ v) dense = limitIn (kind e) v inside below
      where
        inside : ∀ u → Within (kind e) u v → ∃ λ w → Within (kind e) u w × Within (kind e) w v
        inside u lt with dense (inj₂ u) lt
        ... | inj₂ w , x , y = w , x , y

        below : (∀ w → Within (kind e) w v → ⊥) → parityOf T ≡ zero
        below none = unbounded λ r → lift r (dense (inj₁ r) tt)
          where
            lift : ∀ r → (∃ λ s → inj₁ r ≺ s × s ≺ inj₂ v) → ∃ λ q → r ≺ q
            lift r (inj₁ s , x , _) = s , x
            lift r (inj₂ w , _ , y) = ⊥-elim (none w y)

        limitIn : (k : Kind) (v : Slot k) → (∀ u → Within k u v → ∃ λ w → Within k u w × Within k w v) →
          ((∀ w → Within k w v → ⊥) → parityOf T ≡ zero) → hue k (parityOf T) v ≡ zero
        limitIn one _ _ lower = lower λ _ ()
        limitIn (power P) v dense′ _ with Power.predecessor P v
        ... | inj₁ even = even
        ... | inj₂ (u , refl) with dense′ u (Power.stepped P u)
        ...   | w , x , y with Power.next P x
        ...     | inj₁ refl = ⊥-elim (Power.irreflexive P y)
        ...     | inj₂ z = ⊥-elim (Power.irreflexive P (Power.transitive P z y))

    successor : ∀ {T} → Fine T → ∀ (r q : Ranks T) → r ≺ q → (∀ s → r ≺ s → s ≺ q → ⊥) →
      colour q ≡ flip (colour r)
    successor {e ∷ T} fine (inj₁ r) (inj₁ q) lt between =
      successor (tail fine) r q lt (λ s x y → between (inj₁ s) x y)
      where
        tail : ∀ {e T} → Fine (e ∷ T) → Fine T
        tail {T = []} _ = tt
        tail {T = _ ∷ _} (_ , s) = s
    successor {e ∷ T} fine (inj₁ r) (inj₂ v) _ between =
      cross (kind e) (noTop fine) v (λ w lt → between (inj₂ w) tt lt) (λ s lt → between (inj₁ s) lt tt)
      where
        noTop : ∀ {e T} → Fine (e ∷ T) → Powered (kind e) → ¬ Top T
        noTop {T = []} _ _ ()
        noTop {e} {e′ ∷ T} (up , _) pw = notOne (kind e′) (up pw)
          where
            notOne : (k : Kind) → Powered k → ¬ IsOne k
            notOne one () _
            notOne (power _) _ ()

        cross : (k : Kind) → (Powered k → ¬ Top T) → (v : Slot k) → (∀ w → Within k w v → ⊥) →
          (∀ s → r ≺ s → ⊥) → hue k (parityOf T) v ≡ flip (colour r)
        cross one _ tt _ greatest with top? T
        ... | inj₂ nt = ⊥-elim (greatest (proj₁ (above nt r)) (proj₂ (above nt r)))
        ... | inj₁ t with isTop t r
        ...   | inj₁ lt = ⊥-elim (greatest (topRank t) lt)
        ...   | inj₂ refl = sym (colourTop {T} t)
        cross (power P) noTop′ v none greatest with Facts.nonzero P v
        ... | inj₂ lt = ⊥-elim (none (Power.nought P) lt)
        ... | inj₁ refl = ⊥-elim (greatest (proj₁ (above (noTop′ tt) r)) (proj₂ (above (noTop′ tt) r)))
    successor {e ∷ T} fine (inj₂ v) (inj₂ w) lt between =
      within (kind e) v w lt (λ u x y → between (inj₂ u) x y)
      where
        within : (k : Kind) (v w : Slot k) → Within k v w → (∀ u → Within k v u → Within k u w → ⊥) →
          hue k (parityOf T) w ≡ flip (hue k (parityOf T) v)
        within one _ _ ()
        within (power P) v w lt between′ with Power.next P lt
        ... | inj₁ refl = Power.colourStep P v
        ... | inj₂ further = ⊥-elim (between′ (Power.step P v) (Power.stepped P v) further)
    successor {e ∷ T} fine (inj₂ _) (inj₁ _) () _

    greatest : ∀ {T} (m : Ranks T) → (∀ r → r ≺ m ⊎ r ≡ m) → parityOf T ≡ flip (colour m)
    greatest {e ∷ T} (inj₁ m) all with all (inj₂ (someSlot (kind e)))
    ... | inj₁ ()
    ... | inj₂ ()
    greatest {e ∷ T} (inj₂ v) all = greatestIn (kind e) v (λ w → inner w (all (inj₂ w)))
      where
        inner : ∀ w → _≺_ {e ∷ T} (inj₂ w) (inj₂ v) ⊎ _≡_ {A = Ranks (e ∷ T)} (inj₂ w) (inj₂ v) →
          Within (kind e) w v ⊎ w ≡ v
        inner w (inj₁ lt) = inj₁ lt
        inner w (inj₂ eq) = inj₂ (highInjective eq)

        greatestIn : (k : Kind) (v : Slot k) → (∀ w → Within k w v ⊎ w ≡ v) →
          beyond k (parityOf T) ≡ flip (hue k (parityOf T) v)
        greatestIn one _ _ = refl
        greatestIn (power P) v all′ with all′ (Power.step P v)
        ... | inj₁ lt = ⊥-elim (Power.irreflexive P (Power.transitive P lt (Power.stepped P v)))
        ... | inj₂ eq = ⊥-elim (Power.irreflexive P (subst (Power._⊏_ P v) eq (Power.stepped P v)))

open Order public using (_≺_; _≺?_)

-- Codes.
slotOf : (k : Kind) → ℕ → Slot k
slotOf one _ = tt
slotOf (power P) = Power.decode P

slotCode : (k : Kind) → Slot k → ℕ
slotCode one _ = 0
slotCode (power P) = Power.encode P

slotOf-code : (k : Kind) (b : Slot k) → slotOf k (slotCode k b) ≡ b
slotOf-code one tt = refl
slotOf-code (power P) = Power.decoded P

blockOf : ∀ e → ℕ → Slot (kind e)
blockOf e = slotOf (kind e)

-- A nonempty stack.
data Stack : List X → Set where
  bottom : ∀ e → Stack (e ∷ [])
  over : ∀ e {e′ T} → Stack (e′ ∷ T) → Stack (e ∷ e′ ∷ T)

mutual
  rankOf : ∀ {T} → Stack T → ℕ → Ranks T
  rankOf (bottom e) c = inj₂ (blockOf e c)
  rankOf (over e s) c = choice e s (diagonal c)

  -- A first component 0 picks the highest block.
  choice : ∀ e {e′ T} → Stack (e′ ∷ T) → ℕ × ℕ → Ranks (e ∷ e′ ∷ T)
  choice e s (ℕ.zero , r) = inj₂ (blockOf e r)
  choice e s (ℕ.suc _ , r) = inj₁ (rankOf s r)

codeOf : ∀ {T} → Stack T → Ranks T → ℕ
codeOf (bottom e) (inj₂ b) = slotCode (kind e) b
codeOf (over e s) (inj₂ b) = pairCode 0 (slotCode (kind e) b)
codeOf (over e s) (inj₁ r) = pairCode 1 (codeOf s r)

rankOf-code : ∀ {T} (s : Stack T) r → rankOf s (codeOf s r) ≡ r
rankOf-code (bottom e) (inj₂ b) = cong inj₂ (slotOf-code (kind e) b)
rankOf-code (over e s) (inj₂ b) =
  trans (cong (choice e s) (paired 0 (slotCode (kind e) b))) (cong inj₂ (slotOf-code (kind e) b))
rankOf-code (over e s) (inj₁ r) =
  trans (cong (choice e s) (paired 1 (codeOf s r))) (cong inj₁ (rankOf-code s r))

stacked : ∀ {T} → Stack T → Fine T → Presentation
stacked {T} s fine = record
  { Rank = Ranks T
  ; _<_ = _≺_
  ; _<?_ = _≺?_
  ; irreflexive = λ {r} → Order.irreflexive {T} {r}
  ; transitive = λ {r} {q} {s} → Order.transitive {T} {r} {q} {s}
  ; trichotomous = Order.trichotomous
  ; wellFounded = Order.accessible
  ; colour = Order.colour
  ; top = parityOf T
  ; limit = Order.Laws.limit
  ; successor = Order.Laws.successor fine
  ; unbounded = Order.Laws.unbounded
  ; greatest = Order.Laws.greatest
  ; decode = λ c → just (rankOf s c)
  ; encode = codeOf s
  ; decoded = λ r → cong just (rankOf-code s r)
  }

-- The normal form: the block code of the stack, whose ranks are the ranks.
double : ℕ → ℕ
double ℕ.zero = ℕ.zero
double (ℕ.suc n) = ℕ.suc (ℕ.suc (double n))

-- The slot of a rank of a block: 0 for a singleton, the colour for a power.
topSlot : (k : Kind) → Slot k → Fin 2
topSlot one _ = zero
topSlot (power P) = Power.colour P

widen : ∀ {m} → Fin 2 → Fin (ℕ.suc (ℕ.suc m))
widen zero = zero
widen (suc zero) = suc zero

slot : ∀ {T} → Ranks T → Fin (double (length T))
slot {e ∷ T} (inj₁ r) = suc (suc (slot r))
slot {e ∷ T} (inj₂ v) = widen (topSlot (kind e) v)

module Stacked (n : ℕ) where
  open Codes 1 n
  open Searches n
  open Blocks n

  codeAndSearch : (T : List X) → ∃ Search
  codeAndSearch [] = empty , none
  codeAndSearch (e ∷ T) =
    let L , SL = codeAndSearch T in On.block L SL (kind e) (parityOf T) , On.search L SL (kind e) (parityOf T)

  blocks : List X → Code
  blocks T = proj₁ (codeAndSearch T)

  up : ∀ {T} → Ranks T → Code.Rank (blocks T)
  up {e ∷ T} (inj₁ r) = inj₁ (up {T} r)
  up {e ∷ T} (inj₂ b) = inj₂ b

  down : ∀ {T} → Code.Rank (blocks T) → Ranks T
  down {e ∷ T} (inj₁ r) = inj₁ (down {T} r)
  down {e ∷ T} (inj₂ b) = inj₂ b

  up-mono : ∀ {T} {r q : Ranks T} → r ≺ q → Code._≺_ (blocks T) (up {T} r) (up {T} q)
  up-mono {e ∷ T} {inj₁ r} {inj₁ q} lt = up-mono {T} {r} {q} lt
  up-mono {e ∷ T} {inj₁ _} {inj₂ _} _ = tt
  up-mono {e ∷ T} {inj₂ _} {inj₂ _} lt = lt

  up-reflects : ∀ {T} {r q : Ranks T} → Code._≺_ (blocks T) (up {T} r) (up {T} q) → r ≺ q
  up-reflects {e ∷ T} {inj₁ r} {inj₁ q} lt = up-reflects {T} {r} {q} lt
  up-reflects {e ∷ T} {inj₁ _} {inj₂ _} _ = tt
  up-reflects {e ∷ T} {inj₂ _} {inj₁ _} ()
  up-reflects {e ∷ T} {inj₂ _} {inj₂ _} lt = lt

  down-mono : ∀ {T} {r q : Code.Rank (blocks T)} → Code._≺_ (blocks T) r q → down {T} r ≺ down {T} q
  down-mono {e ∷ T} {inj₁ r} {inj₁ q} lt = down-mono {T} {r} {q} lt
  down-mono {e ∷ T} {inj₁ _} {inj₂ _} _ = tt
  down-mono {e ∷ T} {inj₂ _} {inj₁ _} ()
  down-mono {e ∷ T} {inj₂ _} {inj₂ _} lt = lt

  up-label : ∀ {T} (r : Ranks T) → Code.label (blocks T) (up {T} r) ≡ Order.colour r
  up-label {e ∷ T} (inj₁ r) = up-label {T} r
  up-label {e ∷ T} (inj₂ _) = refl

  down-label : ∀ {T} (r : Code.Rank (blocks T)) → Order.colour (down {T} r) ≡ Code.label (blocks T) r
  down-label {e ∷ T} (inj₁ r) = down-label {T} r
  down-label {e ∷ T} (inj₂ _) = refl

  chooseTop : ∀ {L : Code} {SL : Search L} (k : Kind) → ⟦ On.shapeOf L SL k ⟧ → Fin 2 → Fin n
  chooseTop one i _ = i
  chooseTop {L} {SL} (power P) p c = Vote.source 1 n (Code.shape L) p c

  choose : ∀ {T} → ⟦ Code.shape (blocks T) ⟧ → Fin (double (length T)) → Fin n
  choose {e ∷ T} (p , s) zero = chooseTop {blocks T} {proj₂ (codeAndSearch T)} (kind e) p zero
  choose {e ∷ T} (p , s) (suc zero) = chooseTop {blocks T} {proj₂ (codeAndSearch T)} (kind e) p (suc zero)
  choose {e ∷ T} (p , s) (suc (suc j)) = choose {T} s j

  chosen : ∀ {T} s (r : Ranks T) → Code.source (blocks T) s (up {T} r) ≡ choose {T} s (slot r)
  chosen {e ∷ T} (p , s) (inj₁ r) = chosen {T} s r
  chosen {e ∷ T} (p , s) (inj₂ v) =
    trans (picked (kind e) p v) (sym (widened (topSlot (kind e) v)))
    where
      L = blocks T
      SL = proj₂ (codeAndSearch T)

      picked : (k : Kind) (p : ⟦ On.shapeOf L SL k ⟧) (v : Slot k) →
        On.pickOf L SL k p v ≡ chooseTop {L} {SL} k p (topSlot k v)
      picked one _ _ = refl
      picked (power P) _ _ = refl

      widened : ∀ b → choose {e ∷ T} (p , s) (widen b) ≡ chooseTop {L} {SL} (kind e) p b
      widened zero = refl
      widened (suc zero) = refl

  at : ∀ {T} (st : Stack T) (fine : Fine T) → Form.At (stacked st fine) slot n
  at {T} st fine = record
    { code = blocks T
    ; search = proj₂ (codeAndSearch T)
    ; up = up {T}
    ; down = down {T}
    ; up-mono = λ {r} {q} → up-mono {T} {r} {q}
    ; up-reflects = λ {r} {q} → up-reflects {T} {r} {q}
    ; down-mono = λ {r} {q} → down-mono {T} {r} {q}
    ; up-label = up-label {T}
    ; down-label = down-label {T}
    ; choose = choose {T}
    ; chosen = chosen {T}
    }

normalForm : ∀ {T} (st : Stack T) (fine : Fine T) → Form.Normal (stacked st fine)
normalForm {T} st fine = record { slots = double (length T) ; slot = slot ; at = λ n → Stacked.at n st fine }
