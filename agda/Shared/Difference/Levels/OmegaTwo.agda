{-# OPTIONS --safe #-}

-- The natural presentation of ω·2: a rank is n in the lower copy of ω or
-- ω + n in the upper one, coded by 2n and 2n + 1; and its normal form, the
-- block code of two powers ω stacked, whose strategies copy one of four
-- candidates by the copy and parity of the current rank.
module Shared.Difference.Levels.OmegaTwo where

open import Shared.Difference.Levels.Presentation
open import Shared.Difference.Levels.Search using (module Searches)
import Shared.Difference.Levels.Form as Form
open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.PowerBlock using (module Extend)
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (fromℕ<-cong)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using (<-cmp; ≤-refl; ≤-pred; m≤n⇒m<n∨m≡n; n<1+n)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)

Rank = ℕ ⊎ ℕ

infix 4 _<_
_<_ : Rank → Rank → Set
inj₁ a < inj₁ b = a ℕ.< b
inj₁ _ < inj₂ _ = ⊤
inj₂ _ < inj₁ _ = ⊥
inj₂ a < inj₂ b = a ℕ.< b

_<?_ : ∀ r q → Dec (r < q)
inj₁ a <? inj₁ b = a ℕ.<? b
inj₁ _ <? inj₂ _ = yes tt
inj₂ _ <? inj₁ _ = no λ ()
inj₂ a <? inj₂ b = a ℕ.<? b

colour : Rank → Fin 2
colour (inj₁ a) = a mod 2
colour (inj₂ a) = a mod 2

double : ℕ → ℕ
double ℕ.zero = ℕ.zero
double (ℕ.suc n) = ℕ.suc (ℕ.suc (double n))

split : ℕ → Rank
split ℕ.zero = inj₁ 0
split (ℕ.suc ℕ.zero) = inj₂ 0
split (ℕ.suc (ℕ.suc c)) with split c
... | inj₁ a = inj₁ (ℕ.suc a)
... | inj₂ a = inj₂ (ℕ.suc a)

code : Rank → ℕ
code (inj₁ a) = double a
code (inj₂ a) = ℕ.suc (double a)

private
  splits : ∀ r → split (code r) ≡ r
  splits (inj₁ ℕ.zero) = refl
  splits (inj₁ (ℕ.suc a)) rewrite splits (inj₁ a) = refl
  splits (inj₂ ℕ.zero) = refl
  splits (inj₂ (ℕ.suc a)) rewrite splits (inj₂ a) = refl

  twice : ∀ r → ℕ.suc (ℕ.suc r) mod 2 ≡ r mod 2
  twice r = fromℕ<-cong _ _ refl _ _

  flips : ∀ r → ℕ.suc r mod 2 ≡ flip (r mod 2)
  flips ℕ.zero = refl
  flips (ℕ.suc ℕ.zero) = refl
  flips (ℕ.suc (ℕ.suc r)) = trans (twice (ℕ.suc r)) (trans (flips r) (cong flip (sym (twice r))))

  irreflexive : ∀ {r} → r < r → ⊥
  irreflexive {inj₁ _} lt = ℕₚ.<-irrefl refl lt
  irreflexive {inj₂ _} lt = ℕₚ.<-irrefl refl lt

  transitive : ∀ {r q s} → r < q → q < s → r < s
  transitive {inj₁ _} {inj₁ _} {inj₁ _} a b = ℕₚ.<-trans a b
  transitive {inj₁ _} {inj₁ _} {inj₂ _} _ _ = tt
  transitive {inj₁ _} {inj₂ _} {inj₂ _} _ _ = tt
  transitive {inj₂ _} {inj₂ _} {inj₂ _} a b = ℕₚ.<-trans a b
  transitive {inj₁ _} {inj₂ _} {inj₁ _} _ ()
  transitive {inj₂ _} {inj₂ _} {inj₁ _} _ ()

  cmp : ∀ a b → a ℕ.< b ⊎ a ≡ b ⊎ b ℕ.< a
  cmp a b with <-cmp a b
  ... | tri< lt _ _ = inj₁ lt
  ... | tri≈ _ eq _ = inj₂ (inj₁ eq)
  ... | tri> _ _ gt = inj₂ (inj₂ gt)

  trichotomous : ∀ r q → r < q ⊎ r ≡ q ⊎ q < r
  trichotomous (inj₁ a) (inj₁ b) with cmp a b
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)
  trichotomous (inj₁ _) (inj₂ _) = inj₁ tt
  trichotomous (inj₂ _) (inj₁ _) = inj₂ (inj₂ tt)
  trichotomous (inj₂ a) (inj₂ b) with cmp a b
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)

  lowerAcc : ∀ a → Acc ℕ._<_ a → Acc _<_ (inj₁ a)
  lowerAcc a (acc down) = acc λ { {inj₁ b} lt → lowerAcc b (down lt) ; {inj₂ _} () }

  upperAcc : ∀ a → Acc ℕ._<_ a → Acc _<_ (inj₂ a)
  upperAcc a (acc down) = acc λ
    { {inj₁ b} _ → lowerAcc b (<-wellFounded b)
    ; {inj₂ b} lt → upperAcc b (down lt) }

  wellFounded : ∀ r → Acc _<_ r
  wellFounded (inj₁ a) = lowerAcc a (<-wellFounded a)
  wellFounded (inj₂ a) = upperAcc a (<-wellFounded a)

  tight : ∀ {a b} → a ℕ.< b → (∀ c → a ℕ.< c → c ℕ.< b → ⊥) → b ≡ ℕ.suc a
  tight {a} lt between with m≤n⇒m<n∨m≡n lt
  ... | inj₁ far = ⊥-elim (between (ℕ.suc a) ≤-refl far)
  ... | inj₂ eq = sym eq

  limit : ∀ q → (∀ r → r < q → ∃ λ s → r < s × s < q) → colour q ≡ zero
  limit (inj₁ ℕ.zero) _ = refl
  limit (inj₁ (ℕ.suc m)) dense with dense (inj₁ m) ≤-refl
  ... | inj₁ s , lt , gt = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-trans lt (≤-pred gt)))
  ... | inj₂ _ , _ , ()
  limit (inj₂ ℕ.zero) _ = refl
  limit (inj₂ (ℕ.suc m)) dense with dense (inj₂ m) ≤-refl
  ... | inj₂ s , lt , gt = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-trans lt (≤-pred gt)))
  ... | inj₁ _ , () , _

  successor : ∀ r q → r < q → (∀ s → r < s → s < q → ⊥) → colour q ≡ flip (colour r)
  successor (inj₁ a) (inj₁ b) lt between
    rewrite tight lt (λ c below above → between (inj₁ c) below above) = flips a
  successor (inj₁ a) (inj₂ b) _ between = ⊥-elim (between (inj₁ (ℕ.suc a)) ≤-refl tt)
  successor (inj₂ a) (inj₂ b) lt between
    rewrite tight lt (λ c below above → between (inj₂ c) below above) = flips a

  greatest : ∀ m → (∀ r → r < m ⊎ r ≡ m) → zero ≡ flip (colour m)
  greatest (inj₁ a) all with all (inj₂ 0)
  ... | inj₁ ()
  ... | inj₂ ()
  greatest (inj₂ a) all with all (inj₂ (ℕ.suc a))
  ... | inj₁ lt = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-trans (n<1+n a) lt))
  ... | inj₂ ()

omega·2 : Presentation
omega·2 = record
  { Rank = Rank
  ; _<_ = _<_
  ; _<?_ = _<?_
  ; irreflexive = irreflexive
  ; transitive = transitive
  ; trichotomous = trichotomous
  ; wellFounded = wellFounded
  ; colour = colour
  ; top = zero
  ; limit = limit
  ; successor = successor
  ; unbounded = λ _ → refl
  ; greatest = greatest
  ; decode = λ c → just (split c)
  ; encode = code
  ; decoded = λ r → cong just (splits r)
  }

-- The slot of a rank: its copy and its parity.
slot : Rank → Fin 4
slot (inj₁ a) with a mod 2
... | zero = zero
... | suc zero = suc zero
slot (inj₂ a) with a mod 2
... | zero = suc (suc zero)
... | suc zero = suc (suc (suc zero))

module Stack (n : ℕ) where
  open Codes 1 n
  module Lower = Extend empty ⊥ (λ ()) (λ ())
  module Upper = Extend Lower.power ⊥ (λ ()) (λ ())
  module P = Power ⊥ (λ ()) (λ ())
  open Searches n

  block : Code
  block = Upper.power

  search : Search block
  search = power Lower.power (power empty none ⊥ (λ ()) (λ ())) ⊥ (λ ()) (λ ())

  Ranks = Code.Rank block

  up : Rank → Ranks
  up (inj₁ a) = inj₁ (inj₂ ([] , a))
  up (inj₂ a) = inj₂ ([] , a)

  down : Ranks → Rank
  down (inj₁ (inj₂ (_ , a))) = inj₁ a
  down (inj₂ (_ , a)) = inj₂ a

  up-mono : ∀ {r q} → r < q → Code._≺_ block (up r) (up q)
  up-mono {inj₁ _} {inj₁ _} lt = P.low (λ ()) lt
  up-mono {inj₁ _} {inj₂ _} _ = tt
  up-mono {inj₂ _} {inj₂ _} lt = P.low (λ ()) lt

  up-reflects : ∀ {r q} → Code._≺_ block (up r) (up q) → r < q
  up-reflects {inj₁ _} {inj₁ _} (P.low _ lt) = lt
  up-reflects {inj₁ _} {inj₂ _} _ = tt
  up-reflects {inj₂ _} {inj₁ _} ()
  up-reflects {inj₂ _} {inj₂ _} (P.low _ lt) = lt

  down-mono : ∀ {r q} → Code._≺_ block r q → down r < down q
  down-mono {inj₁ (inj₂ _)} {inj₁ (inj₂ _)} (P.low _ lt) = lt
  down-mono {inj₁ (inj₂ _)} {inj₂ _} _ = tt
  down-mono {inj₂ _} {inj₂ _} (P.low _ lt) = lt

  up-label : ∀ r → Code.label block (up r) ≡ colour r
  up-label (inj₁ _) = refl
  up-label (inj₂ _) = refl

  down-label : ∀ r → colour (down r) ≡ Code.label block r
  down-label (inj₁ (inj₂ _)) = refl
  down-label (inj₂ _) = refl

  choose : ⟦ Code.shape block ⟧ → Fin 4 → Fin n
  choose ((_ , i , j) , (_ , k , l) , _) zero = k
  choose ((_ , i , j) , (_ , k , l) , _) (suc zero) = l
  choose ((_ , i , j) , (_ , k , l) , _) (suc (suc zero)) = i
  choose ((_ , i , j) , (_ , k , l) , _) (suc (suc (suc zero))) = j

  chosen : ∀ s r → Code.source block s (up r) ≡ choose s (slot r)
  chosen ((zero , i , j) , (zero , k , l) , _) (inj₁ a) with a mod 2
  ... | zero = refl
  ... | suc zero = refl
  chosen ((zero , i , j) , (zero , k , l) , _) (inj₂ a) with a mod 2
  ... | zero = refl
  ... | suc zero = refl

  at : Form.At omega·2 slot n
  at = record
    { code = block
    ; search = search
    ; up = up
    ; down = down
    ; up-mono = up-mono
    ; up-reflects = up-reflects
    ; down-mono = down-mono
    ; up-label = up-label
    ; down-label = down-label
    ; choose = choose
    ; chosen = chosen
    }

normal : Form.Normal omega·2
normal = record { slots = 4 ; slot = slot ; at = Stack.at }
