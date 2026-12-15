{-# OPTIONS --safe #-}

-- The natural presentation of ω²: (i , n) is ω·i + n, coded by the diagonal
-- enumeration of pairs; and its normal form, one power block of ω² whose
-- exponents are a single label: ω·i + n is the list of i labels with tail n,
-- and the natural sum adds the counts. A strategy copies one of two
-- candidates by the parity of the current rank.
module Shared.Difference.Levels.OmegaSquared where

open import Shared.Difference.Levels.Presentation
open import Shared.Difference.Levels.Search using (module Searches)
import Shared.Difference.Levels.Form as Form
open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.PowerBlock using (module Extend)
open import Shared.Difference.Score using (module Power)
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (fromℕ<-cong)
open import Data.List using (List; []; _∷_; length; replicate)
open import Data.List.Properties using (length-replicate)
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using (<-cmp; ≤-refl; ≤-pred; m≤n⇒m<n∨m≡n; n<1+n)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Relation.Nullary using (Dec; yes; no)

Rank = ℕ × ℕ

infix 4 _<_
_<_ : Rank → Rank → Set
(i , n) < (j , m) = i ℕ.< j ⊎ (i ≡ j × n ℕ.< m)

_<?_ : ∀ r q → Dec (r < q)
(i , n) <? (j , m) with i ℕ.<? j | i ℕ.≟ j | n ℕ.<? m
... | yes lt | _ | _ = yes (inj₁ lt)
... | no _ | yes eq | yes lt = yes (inj₂ (eq , lt))
... | no ne | yes _ | no ne′ = no λ { (inj₁ lt) → ne lt ; (inj₂ (_ , lt)) → ne′ lt }
... | no ne | no ne′ | _ = no λ { (inj₁ lt) → ne lt ; (inj₂ (eq , _)) → ne′ eq }

colour : Rank → Fin 2
colour (_ , n) = n mod 2

private
  twice : ∀ r → ℕ.suc (ℕ.suc r) mod 2 ≡ r mod 2
  twice r = fromℕ<-cong _ _ refl _ _

  flips : ∀ r → ℕ.suc r mod 2 ≡ flip (r mod 2)
  flips ℕ.zero = refl
  flips (ℕ.suc ℕ.zero) = refl
  flips (ℕ.suc (ℕ.suc r)) = trans (twice (ℕ.suc r)) (trans (flips r) (cong flip (sym (twice r))))

  irreflexive : ∀ {r} → r < r → ⊥
  irreflexive (inj₁ lt) = ℕₚ.<-irrefl refl lt
  irreflexive (inj₂ (_ , lt)) = ℕₚ.<-irrefl refl lt

  transitive : ∀ {r q s} → r < q → q < s → r < s
  transitive (inj₁ a) (inj₁ b) = inj₁ (ℕₚ.<-trans a b)
  transitive (inj₁ a) (inj₂ (refl , _)) = inj₁ a
  transitive (inj₂ (refl , _)) (inj₁ b) = inj₁ b
  transitive (inj₂ (refl , a)) (inj₂ (refl , b)) = inj₂ (refl , ℕₚ.<-trans a b)

  trichotomous : ∀ r q → r < q ⊎ r ≡ q ⊎ q < r
  trichotomous (i , n) (j , m) with <-cmp i j
  ... | tri< lt _ _ = inj₁ (inj₁ lt)
  ... | tri> _ _ gt = inj₂ (inj₂ (inj₁ gt))
  ... | tri≈ _ refl _ with <-cmp n m
  ...   | tri< lt _ _ = inj₁ (inj₂ (refl , lt))
  ...   | tri≈ _ refl _ = inj₂ (inj₁ refl)
  ...   | tri> _ _ gt = inj₂ (inj₂ (inj₂ (refl , gt)))

  accAt : ∀ i → Acc ℕ._<_ i → ∀ n → Acc ℕ._<_ n → Acc _<_ (i , n)
  accAt i (acc di) = inner
    where
      inner : ∀ n → Acc ℕ._<_ n → Acc _<_ (i , n)
      inner n (acc dn) = acc λ
        { {j , m} (inj₁ lt) → accAt j (di lt) m (<-wellFounded m)
        ; {_ , m} (inj₂ (refl , lt)) → inner m (dn lt) }

  wellFounded : ∀ r → Acc _<_ r
  wellFounded (i , n) = accAt i (<-wellFounded i) n (<-wellFounded n)

  limit : ∀ q → (∀ r → r < q → ∃ λ s → r < s × s < q) → colour q ≡ zero
  limit (i , ℕ.zero) _ = refl
  limit (i , ℕ.suc m) dense with dense (i , m) (inj₂ (refl , ≤-refl))
  ... | _ , inj₁ a , inj₁ b = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-trans a b))
  ... | _ , inj₁ a , inj₂ (refl , _) = ⊥-elim (ℕₚ.<-irrefl refl a)
  ... | _ , inj₂ (refl , _) , inj₁ b = ⊥-elim (ℕₚ.<-irrefl refl b)
  ... | _ , inj₂ (refl , a) , inj₂ (_ , b) = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-trans a (≤-pred b)))

  successor : ∀ r q → r < q → (∀ s → r < s → s < q → ⊥) → colour q ≡ flip (colour r)
  successor (i , n) (j , m) (inj₁ lt) between =
    ⊥-elim (between (i , ℕ.suc n) (inj₂ (refl , ≤-refl)) (inj₁ lt))
  successor (i , n) (.i , m) (inj₂ (refl , lt)) between with m≤n⇒m<n∨m≡n lt
  ... | inj₁ far = ⊥-elim (between (i , ℕ.suc n) (inj₂ (refl , ≤-refl)) (inj₂ (refl , far)))
  ... | inj₂ refl = flips n

  greatest : ∀ m → (∀ r → r < m ⊎ r ≡ m) → zero ≡ flip (colour m)
  greatest (i , n) all with all (i , ℕ.suc n)
  ... | inj₁ (inj₁ lt) = ⊥-elim (ℕₚ.<-irrefl refl lt)
  ... | inj₁ (inj₂ (_ , lt)) = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-trans (n<1+n n) lt))
  ... | inj₂ ()

omega² : Presentation
omega² = record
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
  ; decode = λ c → just (diagonal c)
  ; encode = λ { (i , n) → proj₁ (reached i n) }
  ; decoded = λ { (i , n) → cong just (proj₂ (reached i n)) }
  }

slot : Rank → Fin 2
slot = colour

module Block (n : ℕ) where
  open Codes 1 n
  module X = Extend empty ⊤ (λ _ _ → ⊥) (λ _ _ → yes refl)
  module P = Power ⊤ (λ _ _ → ⊥) (λ _ _ → yes refl)
  open Searches n

  block : Code
  block = X.power

  search : Search block
  search = power empty none ⊤ (λ _ _ → ⊥) (λ _ _ → yes refl)

  Ranks = Code.Rank block

  counted : ∀ h → P.count h tt ≡ length h
  counted [] = refl
  counted (tt ∷ h) = cong ℕ.suc (counted h)

  labels : ∀ i → length (replicate i tt) ≡ i
  labels i = length-replicate i

  up : Rank → Ranks
  up (i , n) = inj₂ (replicate i tt , n)

  down : Ranks → Rank
  down (inj₂ (h , n)) = length h , n

  -- The order of the block is that of the counts, then of the tails.
  read : ∀ {h k n m} → P._◁_ (h , n) (k , m) → (length h , n) < (length k , m)
  read {h} {k} (P.low p lt) with m≤n⇒m<n∨m≡n (subst₂ ℕ._≤_ (counted h) (counted k) (p tt))
  ... | inj₁ fewer = inj₁ fewer
  ... | inj₂ same = inj₂ (same , lt)
  read {h} {k} (P.high tt _ lt) = inj₁ (subst₂ ℕ._<_ (counted h) (counted k) lt)

  up-mono : ∀ {r q} → r < q → Code._≺_ block (up r) (up q)
  up-mono {i , _} {j , _} (inj₁ lt) = P.high tt (λ _ ())
    (subst₂ ℕ._<_ (sym (trans (counted (replicate i tt)) (labels i)))
      (sym (trans (counted (replicate j tt)) (labels j))) lt)
  up-mono {i , _} {_ , _} (inj₂ (refl , lt)) = P.low (λ _ → ≤-refl) lt

  up-reflects : ∀ {r q} → Code._≺_ block (up r) (up q) → r < q
  up-reflects {i , n} {j , m} lt = subst₂ _<_ (cong (_, n) (labels i)) (cong (_, m) (labels j))
    (read {replicate i tt} {replicate j tt} {n} {m} lt)

  down-mono : ∀ {r q} → Code._≺_ block r q → down r < down q
  down-mono {inj₂ (h , n)} {inj₂ (k , m)} lt = read {h} {k} {n} {m} lt

  up-label : ∀ r → Code.label block (up r) ≡ colour r
  up-label _ = refl

  down-label : ∀ r → colour (down r) ≡ Code.label block r
  down-label (inj₂ _) = refl

  choose : ⟦ Code.shape block ⟧ → Fin 2 → Fin n
  choose ((_ , i , j) , _) zero = i
  choose ((_ , i , j) , _) (suc zero) = j

  chosen : ∀ s r → Code.source block s (up r) ≡ choose s (slot r)
  chosen ((zero , i , j) , _) (_ , m) with m mod 2
  ... | zero = refl
  ... | suc zero = refl

  at : Form.At omega² slot n
  at = record
    { code = block
    ; search = search
    ; up = up
    ; down = down
    ; up-mono = up-mono
    ; up-reflects = up-reflects
    ; down-mono = λ {r} {q} → down-mono {r} {q}
    ; up-label = up-label
    ; down-label = down-label
    ; choose = choose
    ; chosen = chosen
    }

normal : Form.Normal omega²
normal = record { slots = 2 ; slot = slot ; at = Block.at }
