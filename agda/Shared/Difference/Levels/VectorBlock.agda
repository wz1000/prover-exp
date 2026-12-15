{-# OPTIONS --safe #-}

-- The power ω^(k+1) as a power block: its ranks are the vectors of its k + 1
-- coefficients, compared lexicographically from the highest; the natural sum
-- adds them componentwise, the successor and the tag act on the last
-- coefficient, whose parity is the colour, and a vector is coded by unpairing
-- its first coefficient from the code of the rest.
module Shared.Difference.Levels.VectorBlock where

open import Shared.Difference.Levels.Powers using (Power; pairCode; paired)
open import Shared.Difference.Levels.Presentation using (flip)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; toℕ-fromℕ<)
open import Data.Nat using (ℕ; zero; suc; pred; _+_; _*_; _<_; _<?_; _≟_; z≤n; s≤s)
open import Data.Nat.DivMod using (_mod_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using
  (+-monoˡ-<; +-monoʳ-<; ≤-refl; <-≤-trans; +-mono-≤; *-monoˡ-≤; <-cmp; m≤n⇒m<n∨m≡n)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Vec using (Vec; []; _∷_)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (Dec; yes; no)

infix 4 _⊏_
_⊏_ : ∀ {k} → Vec ℕ k → Vec ℕ k → Set
[] ⊏ [] = ⊥
(a ∷ v) ⊏ (b ∷ w) = a < b ⊎ (a ≡ b × v ⊏ w)

infixl 6 _⊕_
_⊕_ : ∀ {k} → Vec ℕ k → Vec ℕ k → Vec ℕ k
[] ⊕ [] = []
(a ∷ v) ⊕ (b ∷ w) = a + b ∷ v ⊕ w

nought : ∀ {k} → Vec ℕ k
nought {zero} = []
nought {suc k} = 0 ∷ nought

left : ∀ {k} {x y : Vec ℕ k} z → x ⊏ y → x ⊕ z ⊏ y ⊕ z
left {x = []} {[]} [] ()
left {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₁ lt) = inj₁ (+-monoˡ-< c lt)
left {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₂ (refl , rest)) = inj₂ (refl , left z rest)

right : ∀ {k} {x y : Vec ℕ k} z → x ⊏ y → z ⊕ x ⊏ z ⊕ y
right {x = []} {[]} [] ()
right {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₁ lt) = inj₁ (+-monoʳ-< c lt)
right {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₂ (refl , rest)) = inj₂ (refl , right z rest)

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
lex? (a ∷ v) (b ∷ w) with a <? b | a ≟ b | lex? v w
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
    outer : ∀ {k} a → Acc _<_ a → (v : Vec ℕ k) → Acc _⊏_ v → Acc _⊏_ (a ∷ v)
    outer a (acc da) = inner
      where
        inner : ∀ v → Acc _⊏_ v → Acc _⊏_ (a ∷ v)
        inner v (acc dv) = acc λ
          { {b ∷ w} (inj₁ lt) → outer b (da lt) w (lex-acc w)
          ; {_ ∷ w} (inj₂ (refl , lt)) → inner w (dv lt) }

nothingBelow : ∀ {k} (v : Vec ℕ k) → v ⊏ nought → ⊥
nothingBelow (a ∷ v) (inj₁ ())
nothingBelow (a ∷ v) (inj₂ (refl , rest)) = nothingBelow v rest

-- The last coefficient.
final : ∀ {k} → Vec ℕ (suc k) → ℕ
final {zero} (a ∷ []) = a
final {suc k} (a ∷ v) = final v

atFinal : ∀ {k} → (ℕ → ℕ) → Vec ℕ (suc k) → Vec ℕ (suc k)
atFinal {zero} f (a ∷ []) = f a ∷ []
atFinal {suc k} f (a ∷ v) = a ∷ atFinal f v

finalOf : ∀ {k} f (v : Vec ℕ (suc k)) → final (atFinal f v) ≡ f (final v)
finalOf {zero} f (a ∷ []) = refl
finalOf {suc k} f (a ∷ v) = finalOf f v

-- Between v and v with the last coefficient raised by one there is nothing.
stepped : ∀ {k} (v : Vec ℕ (suc k)) → v ⊏ atFinal suc v
stepped {zero} (a ∷ []) = inj₁ ≤-refl
stepped {suc k} (a ∷ v) = inj₂ (refl , stepped v)

next : ∀ {k} {v w : Vec ℕ (suc k)} → v ⊏ w → atFinal suc v ≡ w ⊎ atFinal suc v ⊏ w
next {zero} {a ∷ []} {b ∷ []} (inj₁ lt) with m≤n⇒m<n∨m≡n lt
... | inj₁ far = inj₂ (inj₁ far)
... | inj₂ refl = inj₁ refl
next {zero} {a ∷ []} {b ∷ []} (inj₂ (_ , ()))
next {suc k} {a ∷ v} {b ∷ w} (inj₁ lt) = inj₂ (inj₁ lt)
next {suc k} {a ∷ v} {.a ∷ w} (inj₂ (refl , rest)) with next rest
... | inj₁ eq = inj₁ (cong (a ∷_) eq)
... | inj₂ lt = inj₂ (inj₂ (refl , lt))

raised : ∀ {k} (v : Vec ℕ (suc k)) t → final v ≡ suc t → atFinal suc (atFinal pred v) ≡ v
raised {zero} (a ∷ []) t refl = refl
raised {suc k} (a ∷ v) t eq = cong (a ∷_) (raised v t eq)

colour : ∀ {k} → Vec ℕ (suc k) → Fin 2
colour v = final v mod 2

colourStep : ∀ {k} (v : Vec ℕ (suc k)) → colour (atFinal suc v) ≡ flip (colour v)
colourStep v = trans (cong (_mod 2) (finalOf suc v)) (flipMod (final v))
  where
    flipMod : ∀ t → suc t mod 2 ≡ flip (t mod 2)
    flipMod zero = refl
    flipMod (suc zero) = refl
    flipMod (suc (suc t)) = flipMod t

predecessor : ∀ {k} (v : Vec ℕ (suc k)) → colour v ≡ Fin.zero ⊎ ∃ λ u → atFinal suc u ≡ v
predecessor v with final v in fv
... | zero = inj₁ refl
... | suc t = inj₂ (atFinal pred v , raised v t fv)

tag : ∀ {k} → Vec ℕ (suc k) → Fin 2 → Vec ℕ (suc k)
tag v b = atFinal (λ t → toℕ b + t * 2) v

read-tag : ∀ {k} (v : Vec ℕ (suc k)) b → colour (tag v b) ≡ b
read-tag v b = trans (cong (_mod 2) (finalOf (λ t → toℕ b + t * 2) v)) (toℕ-injective
  (trans (toℕ-fromℕ< _) (trans ([m+kn]%n≡m%n (toℕ b) (final v) 2) (m<n⇒m%n≡m (toℕ<n b)))))

separate : ∀ {k} {x y : Vec ℕ (suc k)} (a b : Fin 2) → x ⊏ y → tag x a ⊏ tag y b
separate {zero} {p ∷ []} {q ∷ []} a b (inj₁ lt) =
  inj₁ (<-≤-trans (+-monoˡ-< (p * 2) (toℕ<n a)) (+-mono-≤ z≤n (*-monoˡ-≤ 2 lt)))
separate {zero} {p ∷ []} {q ∷ []} a b (inj₂ (_ , ()))
separate {suc k} {p ∷ x} {q ∷ y} a b (inj₁ lt) = inj₁ lt
separate {suc k} {p ∷ x} {q ∷ y} a b (inj₂ (eq , rest)) = inj₂ (eq , separate a b rest)

-- Codes: the first coefficient paired with the code of the rest.
vecOf : ∀ k → ℕ → Vec ℕ (suc k)
vecOf zero c = c ∷ []
vecOf (suc k) c = proj₁ (diagonal c) ∷ vecOf k (proj₂ (diagonal c))

vecCode : ∀ {k} → Vec ℕ (suc k) → ℕ
vecCode {zero} (a ∷ []) = a
vecCode {suc k} (a ∷ v) = pairCode a (vecCode v)

vecOf-code : ∀ {k} (v : Vec ℕ (suc k)) → vecOf k (vecCode v) ≡ v
vecOf-code {zero} (a ∷ []) = refl
vecOf-code {suc k} (a ∷ v) rewrite paired a (vecCode v) = cong (a ∷_) (vecOf-code v)

vectors : ℕ → Power
vectors k = record
  { B = Vec ℕ (suc k)
  ; _⊏_ = _⊏_
  ; _⊏?_ = lex?
  ; irreflexive = lex-irrefl
  ; transitive = lex-trans
  ; trichotomous = lex-cmp
  ; accessible = lex-acc
  ; nought = nought
  ; least = nothingBelow
  ; step = atFinal suc
  ; stepped = stepped
  ; next = next
  ; colour = colour
  ; colourStep = colourStep
  ; predecessor = predecessor
  ; _⊕_ = _⊕_
  ; left = left
  ; right = right
  ; tag = tag
  ; read-tag = read-tag
  ; separate = separate
  ; decode = vecOf k
  ; encode = vecCode
  ; decoded = vecOf-code
  }
