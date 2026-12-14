{-# OPTIONS --safe #-}

-- The ordinals below Γ₀, in Veblen normal form.
--
-- A term φ⟨ a , b ⟩+ c is read as φ(a, b) plus c, where φ is the binary
-- Veblen function: φ(0, b) = ω^b, and for a > 0 the function φ(a, ·)
-- enumerates the common fixed points of the φ(a′, ·) with a′ < a. Below
-- Γ₀, the least a with φ(a, 0) = a, no other function is needed.
--
-- φ(a, b) is below φ(a′, b′) when it is at most b′, or when a < a′ and b
-- is below φ(a′, b′), or when a = a′ and b < b′. On every term this is a
-- strict order that can be decided. The terms in normal form are those
-- whose terms added do not increase and in which no b is a fixed point of
-- φ(a, ·); on them the order is the order of the ordinals, linear and
-- well-founded.
module Shared.Ordinals.Veblen where

open import Data.Empty using (⊥-elim)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary using (IsStrictTotalOrder; Trichotomous; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_)

infixr 6 φ⟨_,_⟩+_
infix 4 _<ᵛ_ _≤ᵛ_ ⟨_,_⟩≺⟨_,_⟩ _≟_ _<ᵛ?_ _≤ᵛ?_ _<?_ _<ᴺ_ _<_ _≤_ _≈_

data T : Set where
  𝟎 : T
  φ⟨_,_⟩+_ : T → T → T → T

pattern φ⟨_,_⟩ a b = φ⟨ a , b ⟩+ 𝟎

private
  variable
    a b c d a′ b′ c′ d′ a″ b″ a₁ b₁ a₂ b₂ x y z : T

data _<ᵛ_ : T → T → Set
data ⟨_,_⟩≺⟨_,_⟩ : T → T → T → T → Set

data _<ᵛ_ where
  zero< : 𝟎 <ᵛ φ⟨ a , b ⟩+ c
  head< : ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → φ⟨ a , b ⟩+ c <ᵛ φ⟨ a′ , b′ ⟩+ d
  tail< : c <ᵛ d → φ⟨ a , b ⟩+ c <ᵛ φ⟨ a , b ⟩+ d

-- φ(a, b) below φ(a′, b′).
data ⟨_,_⟩≺⟨_,_⟩ where
  arg< : φ⟨ a , b ⟩ <ᵛ b′ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩
  arg≡ : ⟨ a , b ⟩≺⟨ a′ , φ⟨ a , b ⟩ ⟩
  fst< : a <ᵛ a′ → b <ᵛ φ⟨ a′ , b′ ⟩ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩
  snd< : b <ᵛ b′ → ⟨ a , b ⟩≺⟨ a , b′ ⟩

_≤ᵛ_ : T → T → Set
x ≤ᵛ y = x <ᵛ y ⊎ x ≡ y

heads : φ⟨ a , b ⟩+ c <ᵛ φ⟨ a′ , b′ ⟩ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩
heads (head< p) = p
heads (tail< ())

-- What is added does not matter once the leading terms differ.
retail : φ⟨ a , b ⟩+ c <ᵛ φ⟨ a′ , b′ ⟩ → φ⟨ a , b ⟩+ c′ <ᵛ φ⟨ a′ , b′ ⟩+ d
retail p = head< (heads p)

-- Transitive on every term.

<ᵛ-trans : x <ᵛ y → y <ᵛ z → x <ᵛ z
≺-trans : ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → ⟨ a′ , b′ ⟩≺⟨ a″ , b″ ⟩ → ⟨ a , b ⟩≺⟨ a″ , b″ ⟩
≺-< : ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → φ⟨ a′ , b′ ⟩ <ᵛ z → φ⟨ a , b ⟩ <ᵛ z
<-≺ : x <ᵛ φ⟨ a , b ⟩ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → x <ᵛ φ⟨ a′ , b′ ⟩

<ᵛ-trans zero< (head< _) = zero<
<ᵛ-trans zero< (tail< _) = zero<
<ᵛ-trans (head< p) (head< q) = head< (≺-trans p q)
<ᵛ-trans (head< p) (tail< _) = head< p
<ᵛ-trans (tail< _) (head< q) = head< q
<ᵛ-trans (tail< p) (tail< q) = tail< (<ᵛ-trans p q)

≺-trans p (arg< q) = arg< (≺-< p q)
≺-trans p arg≡ = arg< (head< p)
≺-trans (arg< p) (fst< _ q) = heads (<ᵛ-trans p q)
≺-trans arg≡ (fst< _ q) = heads q
≺-trans (fst< p₁ p₂) q@(fst< q₁ _) = fst< (<ᵛ-trans p₁ q₁) (<-≺ p₂ q)
≺-trans (snd< p) (fst< q₁ q₂) = fst< q₁ (<ᵛ-trans p q₂)
≺-trans (arg< p) (snd< q) = arg< (<ᵛ-trans p q)
≺-trans arg≡ (snd< q) = arg< q
≺-trans (fst< p₁ p₂) q@(snd< _) = fst< p₁ (<-≺ p₂ q)
≺-trans (snd< p) (snd< q) = snd< (<ᵛ-trans p q)

≺-< p (head< q) = head< (≺-trans p q)
≺-< p (tail< _) = head< p

<-≺ zero< _ = zero<
<-≺ (head< p) q = head< (≺-trans p q)
<-≺ (tail< ()) _

<ᵛ-≤ᵛ : x <ᵛ y → y ≤ᵛ z → x <ᵛ z
<ᵛ-≤ᵛ p (inj₁ q) = <ᵛ-trans p q
<ᵛ-≤ᵛ p (inj₂ refl) = p

≤ᵛ-<ᵛ : x ≤ᵛ y → y <ᵛ z → x <ᵛ z
≤ᵛ-<ᵛ (inj₁ p) q = <ᵛ-trans p q
≤ᵛ-<ᵛ (inj₂ refl) q = q

≤ᵛ-trans : x ≤ᵛ y → y ≤ᵛ z → x ≤ᵛ z
≤ᵛ-trans p (inj₁ q) = inj₁ (≤ᵛ-<ᵛ p q)
≤ᵛ-trans p (inj₂ refl) = p

𝟎≤ : 𝟎 ≤ᵛ x
𝟎≤ {𝟎} = inj₂ refl
𝟎≤ {φ⟨ _ , _ ⟩+ _} = inj₁ zero<

-- Each argument is below the term.

<φ-snd : ∀ {a} b → b <ᵛ φ⟨ a , b ⟩
<φ-snd 𝟎 = zero<
<φ-snd φ⟨ _ , _ ⟩ = head< arg≡
<φ-snd (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = head< (arg< (tail< zero<))

lead≤ : ∀ {a b} c → φ⟨ a , b ⟩ ≤ᵛ φ⟨ a , b ⟩+ c
lead≤ 𝟎 = inj₂ refl
lead≤ (φ⟨ _ , _ ⟩+ _) = inj₁ (tail< zero<)

≤fst-<φ : ∀ {a b} x → x ≤ᵛ a → x <ᵛ φ⟨ a , b ⟩
≤fst-<φ 𝟎 _ = zero<
≤fst-<φ (φ⟨ x₁ , x₂ ⟩+ x₃) p = head< (fst< (<ᵛ-≤ᵛ (≤fst-<φ x₁ (inj₂ refl)) q)
                                           (≤fst-<φ x₂ (inj₁ (<ᵛ-≤ᵛ (<φ-snd x₂) q))))
  where
    q = ≤ᵛ-trans (lead≤ x₃) p

<φ-fst : ∀ a {b} → a <ᵛ φ⟨ a , b ⟩
<φ-fst a = ≤fst-<φ a (inj₂ refl)

-- Irreflexive on every term.

<ᵛ-irrefl : ∀ x → ¬ x <ᵛ x
≺-irrefl : ∀ a b → ¬ ⟨ a , b ⟩≺⟨ a , b ⟩

<ᵛ-irrefl 𝟎 ()
<ᵛ-irrefl (φ⟨ a , b ⟩+ _) (head< p) = ≺-irrefl a b p
<ᵛ-irrefl (φ⟨ _ , _ ⟩+ c) (tail< p) = <ᵛ-irrefl c p

≺-irrefl a b (arg< p) = <ᵛ-irrefl b (<ᵛ-trans (<φ-snd b) p)
≺-irrefl a b (fst< p _) = <ᵛ-irrefl a p
≺-irrefl a b (snd< p) = <ᵛ-irrefl b p

<ᵛ-asym : x <ᵛ y → ¬ y <ᵛ x
<ᵛ-asym {x} p q = <ᵛ-irrefl x (<ᵛ-trans p q)

-- Decidable on every term.

_≟_ : (x y : T) → Dec (x ≡ y)
𝟎 ≟ 𝟎 = yes refl
𝟎 ≟ φ⟨ _ , _ ⟩+ _ = no λ ()
φ⟨ _ , _ ⟩+ _ ≟ 𝟎 = no λ ()
φ⟨ a , b ⟩+ c ≟ φ⟨ a′ , b′ ⟩+ c′ with a ≟ a′ | b ≟ b′ | c ≟ c′
... | yes refl | yes refl | yes refl = yes refl
... | no ne | _ | _ = no λ { refl → ne refl }
... | yes _ | no ne | _ = no λ { refl → ne refl }
... | yes _ | yes _ | no ne = no λ { refl → ne refl }

_<ᵛ?_ : ∀ x y → Dec (x <ᵛ y)
≺? : ∀ a b a′ b′ → Dec (⟨ a , b ⟩≺⟨ a′ , b′ ⟩)
φ<? : ∀ a b y → Dec (φ⟨ a , b ⟩ <ᵛ y)
<φ? : ∀ x a b → Dec (x <ᵛ φ⟨ a , b ⟩)

𝟎 <ᵛ? 𝟎 = no λ ()
𝟎 <ᵛ? φ⟨ _ , _ ⟩+ _ = yes zero<
φ⟨ _ , _ ⟩+ _ <ᵛ? 𝟎 = no λ ()
φ⟨ a , b ⟩+ c <ᵛ? φ⟨ a′ , b′ ⟩+ d with ≺? a b a′ b′ | a ≟ a′ ×? b ≟ b′ | c <ᵛ? d
... | yes p | _ | _ = yes (head< p)
... | no _ | yes (refl , refl) | yes q = yes (tail< q)
... | no ¬p | yes (refl , refl) | no ¬q = no λ { (head< p) → ¬p p ; (tail< q) → ¬q q }
... | no ¬p | no ne | _ = no λ { (head< p) → ¬p p ; (tail< _) → ne (refl , refl) }

≺? a b a′ b′
  with φ<? a b b′ | b′ ≟ φ⟨ a , b ⟩ | a <ᵛ? a′ ×? <φ? b a′ b′ | a ≟ a′ ×? b <ᵛ? b′
... | yes p | _ | _ | _ = yes (arg< p)
... | no _ | yes refl | _ | _ = yes arg≡
... | no _ | no _ | yes (p , q) | _ = yes (fst< p q)
... | no _ | no _ | no _ | yes (refl , q) = yes (snd< q)
... | no n₁ | no n₂ | no n₃ | no n₄ = no λ where
  (arg< p) → n₁ p
  arg≡ → n₂ refl
  (fst< p q) → n₃ (p , q)
  (snd< q) → n₄ (refl , q)

φ<? a b 𝟎 = no λ ()
φ<? a b (φ⟨ a′ , b′ ⟩+ d) with ≺? a b a′ b′ | a ≟ a′ ×? b ≟ b′ | 𝟎 <ᵛ? d
... | yes p | _ | _ = yes (head< p)
... | no _ | yes (refl , refl) | yes q = yes (tail< q)
... | no ¬p | yes (refl , refl) | no ¬q = no λ { (head< p) → ¬p p ; (tail< q) → ¬q q }
... | no ¬p | no ne | _ = no λ { (head< p) → ¬p p ; (tail< _) → ne (refl , refl) }

<φ? 𝟎 a b = yes zero<
<φ? (φ⟨ a₀ , b₀ ⟩+ c₀) a b with ≺? a₀ b₀ a b
... | yes p = yes (head< p)
... | no ¬p = no λ { (head< p) → ¬p p ; (tail< ()) }

-- Normal forms.

-- The leading term.
lead : T → T
lead 𝟎 = 𝟎
lead (φ⟨ a , b ⟩+ _) = φ⟨ a , b ⟩

-- b is not a fixed point of φ(a, ·): it is not one term φ(a₁, b₁) with
-- a < a₁.
data Unfixed (a : T) : T → Set where
  zero : Unfixed a 𝟎
  sum : Unfixed a (φ⟨ a₁ , b₁ ⟩+ φ⟨ a₂ , b₂ ⟩+ c)
  low : a₁ ≤ᵛ a → Unfixed a φ⟨ a₁ , b₁ ⟩

data Normal : T → Set where
  𝟎 : Normal 𝟎
  φ⟨_,_⟩+_[_,_] : Normal a → Normal b → Normal c → Unfixed a b → lead c ≤ᵛ φ⟨ a , b ⟩ →
                  Normal (φ⟨ a , b ⟩+ c)

unfixed : Unfixed a φ⟨ a₁ , b₁ ⟩ → ¬ a <ᵛ a₁
unfixed (low (inj₁ p)) q = <ᵛ-irrefl _ (<ᵛ-trans p q)
unfixed (low (inj₂ refl)) q = <ᵛ-irrefl _ q

-- Being in normal form can be decided.

_≤ᵛ?_ : ∀ x y → Dec (x ≤ᵛ y)
x ≤ᵛ? y with x <ᵛ? y | x ≟ y
... | yes p | _ = yes (inj₁ p)
... | no _ | yes e = yes (inj₂ e)
... | no ¬p | no ¬e = no λ { (inj₁ p) → ¬p p ; (inj₂ e) → ¬e e }

unfixed? : ∀ a b → Dec (Unfixed a b)
unfixed? a 𝟎 = yes zero
unfixed? a φ⟨ a₁ , b₁ ⟩ with a₁ ≤ᵛ? a
... | yes p = yes (low p)
... | no ¬p = no λ { (low p) → ¬p p }
unfixed? a (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = yes sum

normal? : ∀ x → Dec (Normal x)
normal? 𝟎 = yes 𝟎
normal? (φ⟨ a , b ⟩+ c)
  with normal? a | normal? b | normal? c | unfixed? a b | lead c ≤ᵛ? φ⟨ a , b ⟩
... | yes na | yes nb | yes nc | yes u | yes l = yes φ⟨ na , nb ⟩+ nc [ u , l ]
... | no ¬n | _ | _ | _ | _ = no λ { φ⟨ n , _ ⟩+ _ [ _ , _ ] → ¬n n }
... | yes _ | no ¬n | _ | _ | _ = no λ { φ⟨ _ , n ⟩+ _ [ _ , _ ] → ¬n n }
... | yes _ | yes _ | no ¬n | _ | _ = no λ { φ⟨ _ , _ ⟩+ n [ _ , _ ] → ¬n n }
... | yes _ | yes _ | yes _ | no ¬u | _ = no λ { φ⟨ _ , _ ⟩+ _ [ u , _ ] → ¬u u }
... | yes _ | yes _ | yes _ | yes _ | no ¬l = no λ { φ⟨ _ , _ ⟩+ _ [ _ , l ] → ¬l l }

-- Linear on the terms in normal form.

data Order (x y : T) : Set where
  less : x <ᵛ y → Order x y
  same : x ≡ y → Order x y
  more : y <ᵛ x → Order x y

private
  leading : Normal c → Order (φ⟨ a , b ⟩+ c) φ⟨ a , b ⟩
  leading 𝟎 = same refl
  leading φ⟨ _ , _ ⟩+ _ [ _ , _ ] = more (tail< zero<)

compare : Normal x → Normal y → Order x y
compareφ : Normal a → Normal b → Unfixed a b → Normal a′ → Normal b′ → Unfixed a′ b′ →
           Order φ⟨ a , b ⟩ φ⟨ a′ , b′ ⟩
compare-φ : Normal x → Normal a′ → Normal b′ → Unfixed a′ b′ → Order x φ⟨ a′ , b′ ⟩

compare 𝟎 𝟎 = same refl
compare 𝟎 φ⟨ _ , _ ⟩+ _ [ _ , _ ] = less zero<
compare φ⟨ _ , _ ⟩+ _ [ _ , _ ] 𝟎 = more zero<
compare φ⟨ na , nb ⟩+ nc [ u , _ ] φ⟨ na′ , nb′ ⟩+ nd [ u′ , _ ]
  with compareφ na nb u na′ nb′ u′
... | less p = less (retail p)
... | more p = more (retail p)
... | same refl with compare nc nd
...   | less q = less (tail< q)
...   | same refl = same refl
...   | more q = more (tail< q)

compareφ na nb u na′ nb′ u′ with compare na na′
compareφ na nb u na′ nb′ u′ | less p with compare-φ nb na′ nb′ u′
... | less q = less (head< (fst< p q))
... | same refl = ⊥-elim (unfixed u p)
... | more q = more (head< (arg< q))
compareφ na nb u na′ nb′ u′ | same refl with compare nb nb′
... | less q = less (head< (snd< q))
... | same refl = same refl
... | more q = more (head< (snd< q))
compareφ na nb u na′ nb′ u′ | more p with compare-φ nb′ na nb u
... | less q = more (head< (fst< p q))
... | same refl = ⊥-elim (unfixed u′ p)
... | more q = less (head< (arg< q))

compare-φ 𝟎 _ _ _ = less zero<
compare-φ φ⟨ na , nb ⟩+ nc [ u , _ ] na′ nb′ u′ with compareφ na nb u na′ nb′ u′
... | less p = less (retail p)
... | same refl = leading nc
... | more p = more (retail p)

not< : Normal x → Normal y → ¬ x <ᵛ y → y ≤ᵛ x
not< n m ¬p with compare n m
... | less p = ⊥-elim (¬p p)
... | same refl = inj₂ refl
... | more p = inj₁ p

-- Well-founded on the terms in normal form.

_<ᴺ_ : T → T → Set
x <ᴺ y = Normal x × x <ᵛ y

private
  Below : T → Set
  Below x = ∀ {y} → y <ᴺ x → Acc _<ᴺ_ y

  members : Acc _<ᴺ_ x → Below x
  members (acc r) = r

  nothing-below : Acc _<ᴺ_ 𝟎
  nothing-below = acc λ { (_ , ()) }

  below-lead : lead c ≤ᵛ φ⟨ a₁ , b₁ ⟩ → ⟨ a₁ , b₁ ⟩≺⟨ a , b ⟩ → c <ᵛ φ⟨ a , b ⟩
  below-lead {𝟎} _ _ = zero<
  below-lead {φ⟨ _ , _ ⟩+ _} (inj₁ p) q = head< (≺-trans (heads p) q)
  below-lead {φ⟨ _ , _ ⟩+ _} (inj₂ refl) q = head< q

  -- φ(a, b) + c, from φ(a, b) and c.
  over : Below φ⟨ a , b ⟩ → Acc _<ᴺ_ c → Acc _<ᴺ_ (φ⟨ a , b ⟩+ c)
  over r (acc rc) = acc λ where
    (n , zero<) → r (n , zero<)
    (n , head< p) → r (n , head< p)
    (φ⟨ _ , _ ⟩+ n [ _ , _ ] , tail< q) → over r (rc (n , q))

  -- φ(a, b), from a and b: everything below it is reached by an
  -- induction on a, inside it one on b, and inside that one on the
  -- structure of the term below.
  principal : Acc _<ᴺ_ a → Acc _<ᴺ_ b → Acc _<ᴺ_ φ⟨ a , b ⟩
  principal′ : Below a → Acc _<ᴺ_ b → Acc _<ᴺ_ φ⟨ a , b ⟩
  lesser : Below a → Acc _<ᴺ_ b → Normal y → y <ᵛ φ⟨ a , b ⟩ → Acc _<ᴺ_ y
  lesserφ : Below a → Acc _<ᴺ_ b → Normal a₁ → Normal b₁ → Unfixed a₁ b₁ →
            ⟨ a₁ , b₁ ⟩≺⟨ a , b ⟩ → Acc _<ᴺ_ φ⟨ a₁ , b₁ ⟩

  principal (acc ra) ab = principal′ ra ab

  principal′ ra ab = acc λ { (n , p) → lesser ra ab n p }

  lesser ra ab 𝟎 _ = nothing-below
  lesser ra ab φ⟨ na₁ , nb₁ ⟩+ nc₁ [ u , l ] (head< p) =
    over (members (lesserφ ra ab na₁ nb₁ u p)) (lesser ra ab nc₁ (below-lead l p))
  lesser _ _ _ (tail< ())

  lesserφ ra (acc rb) na₁ nb₁ u (arg< p) = rb (φ⟨ na₁ , nb₁ ⟩+ 𝟎 [ u , 𝟎≤ ] , p)
  lesserφ ra ab na₁ nb₁ u arg≡ = ab
  lesserφ ra ab na₁ nb₁ u (fst< p q) = principal (ra (na₁ , p)) (lesser ra ab nb₁ q)
  lesserφ ra (acc rb) na₁ nb₁ u (snd< p) = principal′ ra (rb (nb₁ , p))

  accessible : Normal x → Acc _<ᴺ_ x
  accessible 𝟎 = nothing-below
  accessible φ⟨ na , nb ⟩+ nc [ _ , _ ] =
    over (members (principal (accessible na) (accessible nb))) (accessible nc)

-- The ordinals below Γ₀.

record O : Set where
  constructor ⟨_∣_⟩
  field
    term : T
    normal : Normal term

open O public

record _<_ (α β : O) : Set where
  constructor lt
  field
    below : term α <ᵛ term β

record _≤_ (α β : O) : Set where
  constructor le
  field
    at-most : term α ≤ᵛ term β

-- Two ordinals are the same when their terms are.
_≈_ : O → O → Set
α ≈ β = term α ≡ term β

private
  variable
    α β γ δ : O

wf : WellFounded _<_
wf ⟨ x ∣ n ⟩ = up (accessible n) n
  where
    up : ∀ {x} → Acc _<ᴺ_ x → (n : Normal x) → Acc _<_ ⟨ x ∣ n ⟩
    up (acc r) _ = acc λ { {⟨ y ∣ m ⟩} (lt p) → up (r (m , p)) m }

<-irrefl : ¬ α < α
<-irrefl {α} (lt p) = <ᵛ-irrefl (term α) p

<-trans : α < β → β < γ → α < γ
<-trans (lt p) (lt q) = lt (<ᵛ-trans p q)

<-asym : α < β → ¬ β < α
<-asym p q = <-irrefl (<-trans p q)

<-≤ : α < β → β ≤ γ → α < γ
<-≤ (lt p) (le q) = lt (<ᵛ-≤ᵛ p q)

≤-< : α ≤ β → β < γ → α < γ
≤-< (le p) (lt q) = lt (≤ᵛ-<ᵛ p q)

≤-trans : α ≤ β → β ≤ γ → α ≤ γ
≤-trans (le p) (le q) = le (≤ᵛ-trans p q)

≤-refl : α ≤ α
≤-refl = le (inj₂ refl)

<⇒≤ : α < β → α ≤ β
<⇒≤ (lt p) = le (inj₁ p)

≈-irrefl : α ≈ β → ¬ α < β
≈-irrefl {β = β} e (lt p) = <ᵛ-irrefl (term β) (subst (_<ᵛ term β) e p)

trichotomous : Trichotomous _≈_ _<_
trichotomous α β with compare (normal α) (normal β)
... | less p = tri< (lt p) (λ e → ≈-irrefl {α} {β} e (lt p)) (<-asym (lt p))
... | same e = tri≈ (≈-irrefl e) e (≈-irrefl (sym e))
... | more q = tri> (<-asym (lt q)) (λ e → ≈-irrefl {β} {α} (sym e) (lt q)) (lt q)

isStrictTotalOrder : IsStrictTotalOrder _≈_ _<_
isStrictTotalOrder = record
  { isStrictPartialOrder = record
    { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
    ; irrefl = ≈-irrefl
    ; trans = <-trans
    ; <-resp-≈ = (λ { {α} e (lt p) → lt (subst (term α <ᵛ_) e p) })
                , (λ { {α} e (lt p) → lt (subst (_<ᵛ term α) e p) })
    }
  ; compare = trichotomous
  }

_<?_ : ∀ α β → Dec (α < β)
α <? β with term α <ᵛ? term β
... | yes p = yes (lt p)
... | no ¬p = no λ { (lt p) → ¬p p }

not<-≤ : ¬ α < β → β ≤ α
not<-≤ {α} {β} ¬p = le (not< (normal α) (normal β) λ p → ¬p (lt p))
