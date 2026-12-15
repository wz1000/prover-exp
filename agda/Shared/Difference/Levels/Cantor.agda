{-# OPTIONS --safe #-}

-- Every ordinal below ω^ω in Cantor normal form, α = ω^(e₁) + ⋯ + ω^(eₘ) with
-- e₁ ≥ ⋯ ≥ eₘ, as a presentation with a normal form. The stack lists the
-- exponents from the last summand, the highest block, down; a rank is a rank
-- of the blocks below or one of the highest block: the point of a singleton,
-- or the coefficients of ω^(k+1) compared lexicographically. The ranks are
-- those of the block code of VectorBlock, so the maps of the normal form are
-- identities. Codes are read by the diagonal enumeration: a first component 0
-- picks the highest block, any other the blocks below.
module Shared.Difference.Levels.Cantor where

open import Shared.Difference.Levels.Presentation
open import Shared.Difference.Levels.VectorBlock as V using (_⊏_; nought; atFinal; final; finalOf)
open import Shared.Difference.Levels.Search using (module Searches)
import Shared.Difference.Levels.Form as Form
open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; length; replicate)
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ; _≤_; _<_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using (<-cmp; ≤-refl; m≤n⇒m<n∨m≡n)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; []; _∷_)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

-- The exponents from the top: each at most the next.
Sorted : List ℕ → Set
Sorted [] = ⊤
Sorted (e ∷ []) = ⊤
Sorted (e ∷ e′ ∷ T) = e ≤ e′ × Sorted (e′ ∷ T)

Block : ℕ → Set
Block ℕ.zero = ⊤
Block (ℕ.suc k) = Vec ℕ (ℕ.suc k)

-- A rank of the blocks below, or one of the highest block.
data Ranks : List ℕ → Set where
  inj₁ : ∀ {e T} → Ranks T → Ranks (e ∷ T)
  inj₂ : ∀ {e T} → Block e → Ranks (e ∷ T)

highInjective : ∀ {e T} {a b : Block e} → _≡_ {A = Ranks (e ∷ T)} (inj₂ a) (inj₂ b) → a ≡ b
highInjective refl = refl

-- The parity of the ordinal a stack presents.
parityOf : List ℕ → Fin 2
parityOf [] = zero
parityOf (ℕ.zero ∷ T) = flip (parityOf T)
parityOf (ℕ.suc _ ∷ T) = zero

-- Vectors, compared lexicographically.
lex-irrefl : ∀ {k} {v : Vec ℕ k} → v ⊏ v → ⊥
lex-irrefl {v = a ∷ v} (inj₁ lt) = ℕₚ.<-irrefl refl lt
lex-irrefl {v = a ∷ v} (inj₂ (_ , rest)) = lex-irrefl rest

lex-trans : ∀ {k} {u v w : Vec ℕ k} → u ⊏ v → v ⊏ w → u ⊏ w
lex-trans {u = []} {[]} {[]} () _
lex-trans {u = a ∷ u} {b ∷ v} {c ∷ w} (inj₁ x) (inj₁ y) = inj₁ (ℕₚ.<-trans x y)
lex-trans {u = a ∷ u} {b ∷ v} {c ∷ w} (inj₁ x) (inj₂ (refl , _)) = inj₁ x
lex-trans {u = a ∷ u} {b ∷ v} {c ∷ w} (inj₂ (refl , _)) (inj₁ y) = inj₁ y
lex-trans {u = a ∷ u} {b ∷ v} {c ∷ w} (inj₂ (refl , x)) (inj₂ (refl , y)) = inj₂ (refl , lex-trans x y)

lex? : ∀ {k} (v w : Vec ℕ k) → Dec (v ⊏ w)
lex? [] [] = no λ ()
lex? (a ∷ v) (b ∷ w) with a ℕ.<? b | a ℕ.≟ b | lex? v w
... | yes lt | _ | _ = yes (inj₁ lt)
... | no _ | yes eq | yes rest = yes (inj₂ (eq , rest))
... | no ne | yes _ | no ne′ = no λ { (inj₁ lt) → ne lt ; (inj₂ (_ , rest)) → ne′ rest }
... | no ne | no ne′ | _ = no λ { (inj₁ lt) → ne lt ; (inj₂ (eq , _)) → ne′ eq }

lex-cmp : ∀ {k} (v w : Vec ℕ k) → v ⊏ w ⊎ v ≡ w ⊎ w ⊏ v
lex-cmp [] [] = inj₂ (inj₁ refl)
lex-cmp (a ∷ v) (b ∷ w) with <-cmp a b
... | tri< lt _ _ = inj₁ (inj₁ lt)
... | tri> _ _ gt = inj₂ (inj₂ (inj₁ gt))
... | tri≈ _ refl _ with lex-cmp v w
...   | inj₁ lt = inj₁ (inj₂ (refl , lt))
...   | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
...   | inj₂ (inj₂ gt) = inj₂ (inj₂ (inj₂ (refl , gt)))

lex-acc : ∀ {k} (v : Vec ℕ k) → Acc _⊏_ v
lex-acc [] = acc λ { {[]} () }
lex-acc (a ∷ v) = outer a (<-wellFounded a) v (lex-acc v)
  where
    outer : ∀ {k} a → Acc ℕ._<_ a → (v : Vec ℕ k) → Acc _⊏_ v → Acc _⊏_ (a ∷ v)
    outer a (acc da) = inner
      where
        inner : ∀ v → Acc _⊏_ v → Acc _⊏_ (a ∷ v)
        inner v (acc dv) = acc λ
          { {b ∷ w} (inj₁ lt) → outer b (da lt) w (lex-acc w)
          ; {_ ∷ w} (inj₂ (refl , lt)) → inner w (dv lt) }

-- Between v and v with the last coefficient raised by one there is nothing.
stepped : ∀ {k} (v : Vec ℕ (ℕ.suc k)) → v ⊏ atFinal ℕ.suc v
stepped {ℕ.zero} (a ∷ []) = inj₁ ≤-refl
stepped {ℕ.suc k} (a ∷ v) = inj₂ (refl , stepped v)

next : ∀ {k} {v w : Vec ℕ (ℕ.suc k)} → v ⊏ w → atFinal ℕ.suc v ≡ w ⊎ atFinal ℕ.suc v ⊏ w
next {ℕ.zero} {a ∷ []} {b ∷ []} (inj₁ lt) with m≤n⇒m<n∨m≡n lt
... | inj₁ far = inj₂ (inj₁ far)
... | inj₂ refl = inj₁ refl
next {ℕ.zero} {a ∷ []} {b ∷ []} (inj₂ (_ , ()))
next {ℕ.suc k} {a ∷ v} {b ∷ w} (inj₁ lt) = inj₂ (inj₁ lt)
next {ℕ.suc k} {a ∷ v} {.a ∷ w} (inj₂ (refl , rest)) with next rest
... | inj₁ eq = inj₁ (cong (a ∷_) eq)
... | inj₂ lt = inj₂ (inj₂ (refl , lt))

-- A vector whose last coefficient is positive has the one below it as predecessor.
lowered : ∀ {k} (v : Vec ℕ (ℕ.suc k)) t → final v ≡ ℕ.suc t → atFinal ℕ.pred v ⊏ v
lowered {ℕ.zero} (a ∷ []) t refl = inj₁ ≤-refl
lowered {ℕ.suc k} (a ∷ v) t eq = inj₂ (refl , lowered v t eq)

raised : ∀ {k} (v : Vec ℕ (ℕ.suc k)) t → final v ≡ ℕ.suc t → atFinal ℕ.suc (atFinal ℕ.pred v) ≡ v
raised {ℕ.zero} (a ∷ []) t refl = refl
raised {ℕ.suc k} (a ∷ v) t eq = cong (a ∷_) (raised v t eq)

nothingBelow : ∀ {k} (v : Vec ℕ k) → v ⊏ nought → ⊥
nothingBelow (a ∷ v) (inj₁ ())
nothingBelow (a ∷ v) (inj₂ (refl , rest)) = nothingBelow v rest

nonzero : ∀ {k} (v : Vec ℕ k) → v ≡ nought ⊎ nought ⊏ v
nonzero [] = inj₁ refl
nonzero (ℕ.zero ∷ v) with nonzero v
... | inj₁ refl = inj₁ refl
... | inj₂ lt = inj₂ (inj₂ (refl , lt))
nonzero (ℕ.suc a ∷ v) = inj₂ (inj₁ (ℕ.s≤s ℕ.z≤n))

flipFlip : ∀ c → flip (flip c) ≡ c
flipFlip zero = refl
flipFlip (suc zero) = refl

module Order where
  infix 4 _≺_
  _≺_ : ∀ {T} → Ranks T → Ranks T → Set
  _≺_ {e ∷ T} (inj₁ r) (inj₁ q) = r ≺ q
  _≺_ {e ∷ T} (inj₁ _) (inj₂ _) = ⊤
  _≺_ {e ∷ T} (inj₂ _) (inj₁ _) = ⊥
  _≺_ {ℕ.zero ∷ T} (inj₂ _) (inj₂ _) = ⊥
  _≺_ {ℕ.suc k ∷ T} (inj₂ v) (inj₂ w) = v ⊏ w

  colour : ∀ {T} → Ranks T → Fin 2
  colour {e ∷ T} (inj₁ r) = colour r
  colour {ℕ.zero ∷ T} (inj₂ _) = parityOf T
  colour {ℕ.suc k ∷ T} (inj₂ v) = V.colour v

  _≺?_ : ∀ {T} (r q : Ranks T) → Dec (r ≺ q)
  _≺?_ {e ∷ T} (inj₁ r) (inj₁ q) = r ≺? q
  _≺?_ {e ∷ T} (inj₁ _) (inj₂ _) = yes tt
  _≺?_ {e ∷ T} (inj₂ _) (inj₁ _) = no λ ()
  _≺?_ {ℕ.zero ∷ T} (inj₂ _) (inj₂ _) = no λ ()
  _≺?_ {ℕ.suc k ∷ T} (inj₂ v) (inj₂ w) = lex? v w

  irreflexive : ∀ {T} {r : Ranks T} → r ≺ r → ⊥
  irreflexive {e ∷ T} {inj₁ r} lt = irreflexive {T} {r} lt
  irreflexive {ℕ.zero ∷ T} {inj₂ _} ()
  irreflexive {ℕ.suc k ∷ T} {inj₂ v} lt = lex-irrefl lt

  transitive : ∀ {T} {r q s : Ranks T} → r ≺ q → q ≺ s → r ≺ s
  transitive {e ∷ T} {inj₁ a} {inj₁ b} {inj₁ c} x y = transitive {T} {a} {b} {c} x y
  transitive {e ∷ T} {inj₁ _} {inj₁ _} {inj₂ _} _ _ = tt
  transitive {e ∷ T} {inj₁ _} {inj₂ _} {inj₂ _} _ _ = tt
  transitive {e ∷ T} {inj₁ _} {inj₂ _} {inj₁ _} _ ()
  transitive {e ∷ T} {inj₂ _} {inj₁ _} {_} ()
  transitive {ℕ.zero ∷ T} {inj₂ _} {inj₂ _} {_} ()
  transitive {ℕ.suc k ∷ T} {inj₂ _} {inj₂ _} {inj₂ _} x y = lex-trans x y
  transitive {ℕ.suc k ∷ T} {inj₂ _} {inj₂ _} {inj₁ _} _ ()

  trichotomous : ∀ {T} (r q : Ranks T) → r ≺ q ⊎ r ≡ q ⊎ q ≺ r
  trichotomous {e ∷ T} (inj₁ r) (inj₁ q) with trichotomous r q
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)
  trichotomous {e ∷ T} (inj₁ _) (inj₂ _) = inj₁ tt
  trichotomous {e ∷ T} (inj₂ _) (inj₁ _) = inj₂ (inj₂ tt)
  trichotomous {ℕ.zero ∷ T} (inj₂ tt) (inj₂ tt) = inj₂ (inj₁ refl)
  trichotomous {ℕ.suc k ∷ T} (inj₂ v) (inj₂ w) with lex-cmp v w
  ... | inj₁ lt = inj₁ lt
  ... | inj₂ (inj₁ refl) = inj₂ (inj₁ refl)
  ... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)

  lifted : ∀ {e T} (r : Ranks T) → Acc _≺_ r → Acc (_≺_ {e ∷ T}) (inj₁ r)
  lifted r (acc down) = acc λ { {inj₁ q} lt → lifted q (down lt) }

  accessible : ∀ {T} (r : Ranks T) → Acc _≺_ r
  accessible {e ∷ T} (inj₁ r) = lifted r (accessible r)
  accessible {ℕ.zero ∷ T} (inj₂ tt) = acc λ { {inj₁ q} _ → lifted q (accessible q) }
  accessible {ℕ.suc k ∷ T} (inj₂ v) = upper v (lex-acc v)
    where
      upper : ∀ v → Acc _⊏_ v → Acc (_≺_ {ℕ.suc k ∷ T}) (inj₂ v)
      upper v (acc down) = acc λ
        { {inj₁ q} _ → lifted q (accessible q)
        ; {inj₂ w} lt → upper w (down lt) }

  -- The top of a stack: a greatest rank exactly when the highest block is a singleton.
  Top : List ℕ → Set
  Top (ℕ.zero ∷ _) = ⊤
  Top _ = ⊥

  above : ∀ {T} → ¬ Top T → (r : Ranks T) → ∃ λ q → r ≺ q
  above {ℕ.zero ∷ T} nt _ = ⊥-elim (nt tt)
  above {ℕ.suc k ∷ T} nt (inj₁ _) = inj₂ nought , tt
  above {ℕ.suc k ∷ T} nt (inj₂ v) = inj₂ (atFinal ℕ.suc v) , stepped v

  topRank : ∀ {T} → Top T → Ranks T
  topRank {ℕ.zero ∷ T} _ = inj₂ tt

  isTop : ∀ {T} (t : Top T) (r : Ranks T) → r ≺ topRank t ⊎ r ≡ topRank t
  isTop {ℕ.zero ∷ T} _ (inj₁ _) = inj₁ tt
  isTop {ℕ.zero ∷ T} _ (inj₂ tt) = inj₂ refl

  parityTop : ∀ {T} → ¬ Top T → parityOf T ≡ zero
  parityTop {[]} _ = refl
  parityTop {ℕ.zero ∷ T} nt = ⊥-elim (nt tt)
  parityTop {ℕ.suc k ∷ T} _ = refl

  top? : ∀ T → Top T ⊎ ¬ Top T
  top? [] = inj₂ λ ()
  top? (ℕ.zero ∷ T) = inj₁ tt
  top? (ℕ.suc k ∷ T) = inj₂ λ ()

  colourTop : ∀ {T} (t : Top T) → flip (colour (topRank t)) ≡ parityOf T
  colourTop {ℕ.zero ∷ T} _ = refl

  module Laws where
    limit : ∀ {T} (q : Ranks T) → (∀ r → r ≺ q → ∃ λ s → r ≺ s × s ≺ q) → colour q ≡ zero
    limit {e ∷ T} (inj₁ q) dense = limit q λ r lt → lowerOf (dense (inj₁ r) lt)
      where
        lowerOf : ∀ {r} → (∃ λ s → inj₁ r ≺ s × s ≺ inj₁ q) → ∃ λ s → r ≺ s × s ≺ q
        lowerOf (inj₁ s , x , y) = s , x , y
        lowerOf (inj₂ _ , _ , ())
    limit {ℕ.zero ∷ T} (inj₂ tt) dense with top? T
    ... | inj₂ nt = parityTop nt
    ... | inj₁ t with dense (inj₁ (topRank t)) tt
    ...   | inj₁ s , x , _ with isTop t s
    ...     | inj₁ y = ⊥-elim (irreflexive {T} (transitive {T} x y))
    ...     | inj₂ refl = ⊥-elim (irreflexive {T} x)
    limit {ℕ.zero ∷ T} (inj₂ tt) dense | inj₁ t | inj₂ _ , _ , ()
    limit {ℕ.suc k ∷ T} (inj₂ v) dense with final v in fv
    ... | ℕ.zero = refl
    ... | ℕ.suc t with dense (inj₂ (atFinal ℕ.pred v)) (lowered v t fv)
    ...   | inj₁ _ , () , _
    ...   | inj₂ w , x , y with next x
    ...     | inj₁ eq = ⊥-elim (lex-irrefl (subst (_⊏ v) (trans (sym eq) (raised v t fv)) y))
    ...     | inj₂ z = ⊥-elim (lex-irrefl (subst (_⊏ v) (raised v t fv) (lex-trans z y)))

    successor : ∀ {T} → Sorted T → ∀ (r q : Ranks T) → r ≺ q → (∀ s → r ≺ s → s ≺ q → ⊥) →
      colour q ≡ flip (colour r)
    successor {e ∷ T} sorted (inj₁ r) (inj₁ q) lt between =
      successor (tail sorted) r q lt (λ s x y → between (inj₁ s) x y)
      where
        tail : ∀ {e T} → Sorted (e ∷ T) → Sorted T
        tail {T = []} _ = tt
        tail {T = _ ∷ _} (_ , s) = s
    successor {ℕ.zero ∷ T} sorted (inj₁ r) (inj₂ tt) _ between with top? T
    ... | inj₂ nt = ⊥-elim (between (inj₁ (proj₁ (above nt r))) (proj₂ (above nt r)) tt)
    ... | inj₁ t with isTop t r
    ...   | inj₁ lt = ⊥-elim (between (inj₁ (topRank t)) lt tt)
    ...   | inj₂ refl = sym (trans (cong flip refl) (colourTop t))
    successor {ℕ.suc k ∷ T} sorted (inj₁ r) (inj₂ v) _ between with nonzero v
    ... | inj₂ lt = ⊥-elim (between (inj₂ nought) tt lt)
    ... | inj₁ refl = ⊥-elim (between (inj₁ (proj₁ (above (noTop sorted) r))) (proj₂ (above (noTop sorted) r)) tt)
      where
        noTop : ∀ {k T} → Sorted (ℕ.suc k ∷ T) → ¬ Top T
        noTop {T = ℕ.zero ∷ T} (() , _) _
        noTop {T = ℕ.suc _ ∷ T} _ ()
    successor {ℕ.suc k ∷ T} sorted (inj₂ v) (inj₂ w) lt between with next lt
    ... | inj₂ further = ⊥-elim (between (inj₂ (atFinal ℕ.suc v)) (stepped v) further)
    ... | inj₁ refl = trans (cong (_mod 2) (finalOf ℕ.suc v)) (flipMod (final v))
      where
        flipMod : ∀ t → ℕ.suc t mod 2 ≡ flip (t mod 2)
        flipMod ℕ.zero = refl
        flipMod (ℕ.suc ℕ.zero) = refl
        flipMod (ℕ.suc (ℕ.suc t)) = flipMod t
    successor {ℕ.zero ∷ T} sorted (inj₂ tt) (inj₂ tt) () _
    successor {e ∷ T} sorted (inj₂ _) (inj₁ _) () _

    unbounded : ∀ {T} → (∀ (r : Ranks T) → ∃ λ q → r ≺ q) → parityOf T ≡ zero
    unbounded {[]} _ = refl
    unbounded {ℕ.zero ∷ T} up with up (inj₂ tt)
    ... | inj₁ _ , ()
    ... | inj₂ tt , ()
    unbounded {ℕ.suc k ∷ T} _ = refl

    greatest : ∀ {T} (m : Ranks T) → (∀ r → r ≺ m ⊎ r ≡ m) → parityOf T ≡ flip (colour m)
    greatest {ℕ.zero ∷ T} (inj₂ tt) _ = refl
    greatest {ℕ.zero ∷ T} (inj₁ m) all with all (inj₂ tt)
    ... | inj₁ ()
    ... | inj₂ ()
    greatest {ℕ.suc k ∷ T} (inj₁ m) all with all (inj₂ nought)
    ... | inj₁ ()
    ... | inj₂ ()
    greatest {ℕ.suc k ∷ T} (inj₂ v) all with all (inj₂ (atFinal ℕ.suc v))
    ... | inj₁ lt = ⊥-elim (lex-irrefl (lex-trans lt (stepped v)))
    ... | inj₂ eq = ⊥-elim (lex-irrefl (subst (v ⊏_) (highInjective eq) (stepped v)))

open Order public using (_≺_; _≺?_)

-- Codes: by the diagonal enumeration, a first component 0 for the highest block.
pairCode : ℕ → ℕ → ℕ
pairCode a b = proj₁ (reached a b)

paired : ∀ a b → diagonal (pairCode a b) ≡ (a , b)
paired a b = proj₂ (reached a b)

vecOf : ∀ k → ℕ → Vec ℕ (ℕ.suc k)
vecOf ℕ.zero c = c ∷ []
vecOf (ℕ.suc k) c = proj₁ (diagonal c) ∷ vecOf k (proj₂ (diagonal c))

vecCode : ∀ {k} → Vec ℕ (ℕ.suc k) → ℕ
vecCode {ℕ.zero} (a ∷ []) = a
vecCode {ℕ.suc k} (a ∷ v) = pairCode a (vecCode v)

vecOf-code : ∀ {k} (v : Vec ℕ (ℕ.suc k)) → vecOf k (vecCode v) ≡ v
vecOf-code {ℕ.zero} (a ∷ []) = refl
vecOf-code {ℕ.suc k} (a ∷ v) rewrite paired a (vecCode v) = cong (a ∷_) (vecOf-code v)

blockOf : ∀ e → ℕ → Block e
blockOf ℕ.zero c = tt
blockOf (ℕ.suc k) c = vecOf k c

blockCode : ∀ {e} → Block e → ℕ
blockCode {ℕ.zero} tt = 0
blockCode {ℕ.suc k} v = vecCode v

blockOf-code : ∀ {e} (b : Block e) → blockOf e (blockCode b) ≡ b
blockOf-code {ℕ.zero} tt = refl
blockOf-code {ℕ.suc k} v = vecOf-code v

-- A nonempty stack.
data Stack : List ℕ → Set where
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
codeOf (bottom e) (inj₂ b) = blockCode b
codeOf (over e s) (inj₂ b) = pairCode 0 (blockCode b)
codeOf (over e s) (inj₁ r) = pairCode 1 (codeOf s r)

rankOf-code : ∀ {T} (s : Stack T) r → rankOf s (codeOf s r) ≡ r
rankOf-code (bottom e) (inj₂ b) = cong inj₂ (blockOf-code b)
rankOf-code (over e s) (inj₂ b) =
  trans (cong (choice e s) (paired 0 (blockCode b))) (cong inj₂ (blockOf-code b))
rankOf-code (over e s) (inj₁ r) =
  trans (cong (choice e s) (paired 1 (codeOf s r))) (cong inj₁ (rankOf-code s r))

cantor : ∀ {T} → Stack T → Sorted T → Presentation
cantor {T} s sorted = record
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
  ; successor = Order.Laws.successor sorted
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

slot : ∀ {T} → Ranks T → Fin (double (length T))
slot {e ∷ T} (inj₁ r) = suc (suc (slot r))
slot {ℕ.zero ∷ T} (inj₂ _) = zero
slot {ℕ.suc k ∷ T} (inj₂ v) with V.colour v
... | zero = zero
... | suc zero = suc zero

module Stacked (n : ℕ) where
  open Codes 1 n
  open Searches n
  open V.Blocks n

  codeAndSearch : (T : List ℕ) → ∃ Search
  codeAndSearch [] = empty , none
  codeAndSearch (ℕ.zero ∷ T) =
    let L , SL = codeAndSearch T in Single.block L SL (parityOf T) , Single.search L SL (parityOf T)
  codeAndSearch (ℕ.suc k ∷ T) =
    let L , SL = codeAndSearch T in Power.block L SL k , Power.search L SL k

  blocks : List ℕ → Code
  blocks T = proj₁ (codeAndSearch T)

  up : ∀ {T} → Ranks T → Code.Rank (blocks T)
  up {ℕ.zero ∷ T} (inj₁ r) = inj₁ (up {T} r)
  up {ℕ.zero ∷ T} (inj₂ b) = inj₂ b
  up {ℕ.suc k ∷ T} (inj₁ r) = inj₁ (up {T} r)
  up {ℕ.suc k ∷ T} (inj₂ b) = inj₂ b

  down : ∀ {T} → Code.Rank (blocks T) → Ranks T
  down {ℕ.zero ∷ T} (inj₁ r) = inj₁ (down {T} r)
  down {ℕ.zero ∷ T} (inj₂ b) = inj₂ b
  down {ℕ.suc k ∷ T} (inj₁ r) = inj₁ (down {T} r)
  down {ℕ.suc k ∷ T} (inj₂ b) = inj₂ b

  up-mono : ∀ {T} {r q : Ranks T} → r ≺ q → Code._≺_ (blocks T) (up {T} r) (up {T} q)
  up-mono {ℕ.zero ∷ T} {inj₁ r} {inj₁ q} lt = up-mono {T} {r} {q} lt
  up-mono {ℕ.zero ∷ T} {inj₁ _} {inj₂ _} _ = tt
  up-mono {ℕ.suc k ∷ T} {inj₁ r} {inj₁ q} lt = up-mono {T} {r} {q} lt
  up-mono {ℕ.suc k ∷ T} {inj₁ _} {inj₂ _} _ = tt
  up-mono {ℕ.suc k ∷ T} {inj₂ _} {inj₂ _} lt = lt

  up-reflects : ∀ {T} {r q : Ranks T} → Code._≺_ (blocks T) (up {T} r) (up {T} q) → r ≺ q
  up-reflects {ℕ.zero ∷ T} {inj₁ r} {inj₁ q} lt = up-reflects {T} {r} {q} lt
  up-reflects {ℕ.zero ∷ T} {inj₁ _} {inj₂ _} _ = tt
  up-reflects {ℕ.zero ∷ T} {inj₂ _} {inj₁ _} ()
  up-reflects {ℕ.zero ∷ T} {inj₂ _} {inj₂ _} ()
  up-reflects {ℕ.suc k ∷ T} {inj₁ r} {inj₁ q} lt = up-reflects {T} {r} {q} lt
  up-reflects {ℕ.suc k ∷ T} {inj₁ _} {inj₂ _} _ = tt
  up-reflects {ℕ.suc k ∷ T} {inj₂ _} {inj₁ _} ()
  up-reflects {ℕ.suc k ∷ T} {inj₂ _} {inj₂ _} lt = lt

  down-mono : ∀ {T} {r q : Code.Rank (blocks T)} → Code._≺_ (blocks T) r q → down {T} r ≺ down {T} q
  down-mono {ℕ.zero ∷ T} {inj₁ r} {inj₁ q} lt = down-mono {T} {r} {q} lt
  down-mono {ℕ.zero ∷ T} {inj₁ _} {inj₂ _} _ = tt
  down-mono {ℕ.zero ∷ T} {inj₂ _} {inj₁ _} ()
  down-mono {ℕ.zero ∷ T} {inj₂ _} {inj₂ _} ()
  down-mono {ℕ.suc k ∷ T} {inj₁ r} {inj₁ q} lt = down-mono {T} {r} {q} lt
  down-mono {ℕ.suc k ∷ T} {inj₁ _} {inj₂ _} _ = tt
  down-mono {ℕ.suc k ∷ T} {inj₂ _} {inj₁ _} ()
  down-mono {ℕ.suc k ∷ T} {inj₂ _} {inj₂ _} lt = lt

  up-label : ∀ {T} (r : Ranks T) → Code.label (blocks T) (up {T} r) ≡ Order.colour r
  up-label {ℕ.zero ∷ T} (inj₁ r) = up-label {T} r
  up-label {ℕ.zero ∷ T} (inj₂ _) = refl
  up-label {ℕ.suc k ∷ T} (inj₁ r) = up-label {T} r
  up-label {ℕ.suc k ∷ T} (inj₂ _) = refl

  down-label : ∀ {T} (r : Code.Rank (blocks T)) → Order.colour (down {T} r) ≡ Code.label (blocks T) r
  down-label {ℕ.zero ∷ T} (inj₁ r) = down-label {T} r
  down-label {ℕ.zero ∷ T} (inj₂ _) = refl
  down-label {ℕ.suc k ∷ T} (inj₁ r) = down-label {T} r
  down-label {ℕ.suc k ∷ T} (inj₂ _) = refl

  choose : ∀ {T} → ⟦ Code.shape (blocks T) ⟧ → Fin (double (length T)) → Fin n
  choose {ℕ.zero ∷ T} (i , s) zero = i
  choose {ℕ.zero ∷ T} (i , s) (suc zero) = i
  choose {ℕ.zero ∷ T} (i , s) (suc (suc j)) = choose {T} s j
  choose {ℕ.suc k ∷ T} ((_ , i , _) , s) zero = i
  choose {ℕ.suc k ∷ T} ((_ , _ , j) , s) (suc zero) = j
  choose {ℕ.suc k ∷ T} (_ , s) (suc (suc j)) = choose {T} s j

  chosen : ∀ {T} s (r : Ranks T) → Code.source (blocks T) s (up {T} r) ≡ choose {T} s (slot r)
  chosen {ℕ.zero ∷ T} (i , s) (inj₁ r) = chosen {T} s r
  chosen {ℕ.zero ∷ T} (i , s) (inj₂ _) = refl
  chosen {ℕ.suc k ∷ T} (p , s) (inj₁ r) = chosen {T} s r
  chosen {ℕ.suc k ∷ T} ((zero , i , j) , s) (inj₂ v) with V.colour v
  ... | zero = refl
  ... | suc zero = refl

  at : ∀ {T} (st : Stack T) (sorted : Sorted T) → Form.At (cantor st sorted) slot n
  at {T} st sorted = record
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

normal : ∀ {T} (st : Stack T) (sorted : Sorted T) → Form.Normal (cantor st sorted)
normal {T} st sorted = record { slots = double (length T) ; slot = slot ; at = λ n → Stacked.at n st sorted }

-- ω^k, one block.
power : ℕ → Presentation
power k = cantor (bottom k) tt

-- ω·(k + 1), k + 1 blocks ω.
times : ∀ k → Stack (replicate (ℕ.suc k) 1)
times ℕ.zero = bottom 1
times (ℕ.suc k) = over 1 (times k)

timesSorted : ∀ k → Sorted (replicate (ℕ.suc k) 1)
timesSorted ℕ.zero = tt
timesSorted (ℕ.suc k) = ≤-refl , timesSorted k

multiple : ℕ → Presentation
multiple k = cantor (times k) (timesSorted k)
