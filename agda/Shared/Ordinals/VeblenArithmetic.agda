{-# OPTIONS --safe #-}

-- Sums, ω^ and the binary Veblen function on the ordinals below Γ₀.
--
-- φ(a, b) is the term φ⟨ a , b ⟩, except when b is itself a single term
-- φ(a₁, b₁) with a < a₁: then b is a fixed point of φ(a, ·), and φ(a, b)
-- is b. Sums are the ordinal sums: the terms on the left below the leading
-- one on the right are absorbed.
module Shared.Ordinals.VeblenArithmetic where

open import Data.Empty using (⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary using (yes; no; ¬_)

open import Shared.Ordinals.Veblen as Veblen

infixl 6 _⊕ᵛ_ _⊕_

private
  variable
    a b c d a′ b′ a₁ b₁ x y z : T
    α β γ δ α′ β′ : O

-- Sums.

_⊕ᵛ_ : T → T → T
𝟎 ⊕ᵛ y = y
(φ⟨ a , b ⟩+ c) ⊕ᵛ y with φ⟨ a , b ⟩ <ᵛ? lead y
... | yes _ = y
... | no _ = φ⟨ a , b ⟩+ (c ⊕ᵛ y)

lead-mono : x <ᵛ y → lead x ≤ᵛ lead y
lead-mono zero< = 𝟎≤
lead-mono (head< p) = inj₁ (head< p)
lead-mono (tail< _) = inj₂ refl

lead-normal : Normal x → Normal (lead x)
lead-normal 𝟎 = 𝟎
lead-normal φ⟨ na , nb ⟩+ _ [ u , _ ] = φ⟨ na , nb ⟩+ 𝟎 [ u , 𝟎≤ ]

below-lead : φ⟨ a , b ⟩ <ᵛ lead y → φ⟨ a , b ⟩+ c <ᵛ y
below-lead {y = φ⟨ _ , _ ⟩+ _} p = retail p

-- What is added is less than the whole.
tail-below : Normal (φ⟨ a , b ⟩+ c) → c <ᵛ φ⟨ a , b ⟩+ c
tail-below φ⟨ _ , _ ⟩+ 𝟎 [ _ , _ ] = zero<
tail-below φ⟨ _ , _ ⟩+ (φ⟨ _ , _ ⟩+ _ [ _ , _ ]) [ _ , inj₁ p ] = retail p
tail-below φ⟨ _ , _ ⟩+ n@(φ⟨ _ , _ ⟩+ _ [ _ , _ ]) [ _ , inj₂ refl ] = tail< (tail-below n)

⊕-𝟎 : ∀ x → x ⊕ᵛ 𝟎 ≡ x
⊕-𝟎 𝟎 = refl
⊕-𝟎 (φ⟨ a , b ⟩+ c) with φ⟨ a , b ⟩ <ᵛ? 𝟎
... | yes ()
... | no _ = cong (φ⟨ a , b ⟩+_) (⊕-𝟎 c)

⊕-mono : ∀ x → y <ᵛ z → x ⊕ᵛ y <ᵛ x ⊕ᵛ z
⊕-mono 𝟎 p = p
⊕-mono {y} {z} (φ⟨ a , b ⟩+ c) p with φ⟨ a , b ⟩ <ᵛ? lead y | φ⟨ a , b ⟩ <ᵛ? lead z
... | yes _ | yes _ = p
... | yes q | no r = ⊥-elim (r (<ᵛ-≤ᵛ q (lead-mono p)))
... | no _ | yes r = below-lead r
... | no _ | no _ = tail< (⊕-mono c p)

≤⊕ᵛ : ∀ x y → x ≤ᵛ x ⊕ᵛ y
≤⊕ᵛ 𝟎 y = 𝟎≤
≤⊕ᵛ (φ⟨ a , b ⟩+ c) y with φ⟨ a , b ⟩ <ᵛ? lead y
... | yes q = inj₁ (below-lead q)
... | no _ with ≤⊕ᵛ c y
...   | inj₁ p = inj₁ (tail< p)
...   | inj₂ p = inj₂ (cong (φ⟨ a , b ⟩+_) p)

private
  ⊕≤-step : Normal y → lead y ≤ᵛ φ⟨ a , b ⟩ → y ≤ᵛ z → y ≤ᵛ φ⟨ a , b ⟩+ z
  ⊕≤-step 𝟎 _ _ = 𝟎≤
  ⊕≤-step φ⟨ _ , _ ⟩+ _ [ _ , _ ] (inj₁ p) _ = inj₁ (retail p)
  ⊕≤-step n@(φ⟨ _ , _ ⟩+ _ [ _ , _ ]) (inj₂ refl) ih =
    inj₁ (tail< (<ᵛ-≤ᵛ (tail-below n) ih))

⊕≤ᵛ : Normal x → Normal y → y ≤ᵛ x ⊕ᵛ y
⊕≤ᵛ 𝟎 m = inj₂ refl
⊕≤ᵛ {φ⟨ a , b ⟩+ c} {y} φ⟨ na , nb ⟩+ nc [ u , _ ] m with φ⟨ a , b ⟩ <ᵛ? lead y
... | yes _ = inj₂ refl
... | no r = ⊕≤-step m (not< φ⟨ na , nb ⟩+ 𝟎 [ u , 𝟎≤ ] (lead-normal m) r) (⊕≤ᵛ nc m)

lead-⊕ : ∀ x y → lead (x ⊕ᵛ y) ≡ lead x ⊎ lead (x ⊕ᵛ y) ≡ lead y
lead-⊕ 𝟎 y = inj₂ refl
lead-⊕ (φ⟨ a , b ⟩+ c) y with φ⟨ a , b ⟩ <ᵛ? lead y
... | yes _ = inj₂ refl
... | no _ = inj₁ refl

⊕-normal : Normal x → Normal y → Normal (x ⊕ᵛ y)
⊕-normal 𝟎 m = m
⊕-normal {φ⟨ a , b ⟩+ c} {y} φ⟨ na , nb ⟩+ nc [ u , l ] m with φ⟨ a , b ⟩ <ᵛ? lead y
... | yes _ = m
... | no r = φ⟨ na , nb ⟩+ ⊕-normal nc m [ u , bound (lead-⊕ c y) ]
  where
    bound : lead (c ⊕ᵛ y) ≡ lead c ⊎ lead (c ⊕ᵛ y) ≡ lead y → lead (c ⊕ᵛ y) ≤ᵛ φ⟨ a , b ⟩
    bound (inj₁ e) = subst (_≤ᵛ φ⟨ a , b ⟩) (sym e) l
    bound (inj₂ e) =
      subst (_≤ᵛ φ⟨ a , b ⟩) (sym e) (not< φ⟨ na , nb ⟩+ 𝟎 [ u , 𝟎≤ ] (lead-normal m) r)

-- Below a single term φ(a, b), sums stay below it.
⊕-below : x <ᵛ φ⟨ a , b ⟩ → y <ᵛ φ⟨ a , b ⟩ → x ⊕ᵛ y <ᵛ φ⟨ a , b ⟩
⊕-below zero< q = q
⊕-below {φ⟨ a₁ , b₁ ⟩+ _} {y = y} (head< p) q with φ⟨ a₁ , b₁ ⟩ <ᵛ? lead y
... | yes _ = q
... | no _ = head< p
⊕-below (tail< ()) _

-- The Veblen function.

φᵛ : T → T → T
φᵛ a 𝟎 = φ⟨ a , 𝟎 ⟩
φᵛ a φ⟨ a₁ , b₁ ⟩ with a <ᵛ? a₁
... | yes _ = φ⟨ a₁ , b₁ ⟩
... | no _ = φ⟨ a , φ⟨ a₁ , b₁ ⟩ ⟩
φᵛ a b@(φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = φ⟨ a , b ⟩

-- b is not one term φ(a₁, b₁) with a < a₁.
Free : T → T → Set
Free a b = ∀ {a₁ b₁} → b ≡ φ⟨ a₁ , b₁ ⟩ → ¬ a <ᵛ a₁

data View : T → T → T → Set where
  fixed : a <ᵛ a₁ → View a φ⟨ a₁ , b₁ ⟩ φ⟨ a₁ , b₁ ⟩
  moved : Free a b → View a b φ⟨ a , b ⟩

view : ∀ a b → View a b (φᵛ a b)
view a 𝟎 = moved λ ()
view a φ⟨ a₁ , b₁ ⟩ with a <ᵛ? a₁
... | yes p = fixed p
... | no ¬p = moved λ { refl → ¬p }
view a (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = moved λ ()

free-unfixed : Normal a → Normal b → Free a b → Unfixed a b
free-unfixed _ 𝟎 _ = zero
free-unfixed na φ⟨ na₁ , _ ⟩+ 𝟎 [ _ , _ ] f = low (not< na na₁ (f refl))
free-unfixed _ φ⟨ _ , _ ⟩+ (φ⟨ _ , _ ⟩+ _ [ _ , _ ]) [ _ , _ ] _ = sum

φᵛ-normal : Normal a → Normal b → Normal (φᵛ a b)
φᵛ-normal {a} {b} na nb with φᵛ a b | view a b
... | _ | fixed _ = nb
... | _ | moved f = φ⟨ na , nb ⟩+ 𝟎 [ free-unfixed na nb f , 𝟎≤ ]

-- φ(a, b) is one term φ(c, d) with a ≤ c.
data Single (a : T) : T → Set where
  single : ∀ {c d} → a ≤ᵛ c → Single a φ⟨ c , d ⟩

φᵛ-single : ∀ a b → Single a (φᵛ a b)
φᵛ-single a b with φᵛ a b | view a b
... | _ | fixed p = single (inj₁ p)
... | _ | moved _ = single (inj₂ refl)

φᵛ-at-fixed : ∀ {c d} → a <ᵛ c → φᵛ a φ⟨ c , d ⟩ ≡ φ⟨ c , d ⟩
φᵛ-at-fixed {a} {c} p with a <ᵛ? c
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p p)

-- φ(a, φ(a₁, b₁)) = φ(a₁, b₁) when a < a₁.
φᵛ-fixed : a <ᵛ a₁ → φᵛ a (φᵛ a₁ b₁) ≡ φᵛ a₁ b₁
φᵛ-fixed {a₁ = a₁} {b₁} p with φᵛ a₁ b₁ | φᵛ-single a₁ b₁
... | _ | single q = φᵛ-at-fixed (<ᵛ-≤ᵛ p q)

φᵛ-mono₂ : b <ᵛ b′ → φᵛ a b <ᵛ φᵛ a b′
φᵛ-mono₂ {b} {b′} {a} p with φᵛ a b | view a b | φᵛ a b′ | view a b′
... | _ | fixed _ | _ | fixed _ = p
... | _ | fixed _ | _ | moved _ = head< (arg< p)
... | _ | moved _ | _ | fixed q = head< (fst< q p)
... | _ | moved _ | _ | moved _ = head< (snd< p)

φᵛ-mono₁ : a <ᵛ a′ → φᵛ a b ≤ᵛ φᵛ a′ b
φᵛ-mono₁ {a} {a′} {b} p with φᵛ a b | view a b | φᵛ a′ b | view a′ b
... | _ | fixed _ | _ | fixed _ = inj₂ refl
... | _ | fixed _ | _ | moved _ = inj₁ (<φ-snd _)
... | _ | moved f | _ | fixed q = ⊥-elim (f refl (<ᵛ-trans p q))
... | _ | moved _ | _ | moved _ = inj₁ (head< (fst< p (<φ-snd b)))

φᵛ-<-fst : a <ᵛ a′ → b <ᵛ φᵛ a′ b′ → φᵛ a b <ᵛ φᵛ a′ b′
φᵛ-<-fst {a} {a′} {b} {b′} p q with φᵛ a b | view a b
... | _ | fixed _ = q
... | _ | moved _ with φᵛ a′ b′ | view a′ b′
...   | _ | fixed r = head< (fst< (<ᵛ-trans p r) q)
...   | _ | moved _ = head< (fst< p q)

≤φᵛ : ∀ a b → b ≤ᵛ φᵛ a b
≤φᵛ a b with φᵛ a b | view a b
... | _ | fixed _ = inj₂ refl
... | _ | moved _ = inj₁ (<φ-snd b)

<φᵛ : ∀ a b → a <ᵛ φᵛ a b
<φᵛ a b with φᵛ a b | view a b
... | _ | fixed {a₁ = a₁} p = <ᵛ-trans p (<φ-fst a₁)
... | _ | moved _ = <φ-fst a

-- φ(a, b) is a power of ω, so sums below it stay below it.
φᵛ-closed : x <ᵛ φᵛ a b → y <ᵛ φᵛ a b → x ⊕ᵛ y <ᵛ φᵛ a b
φᵛ-closed {a = a} {b} p q with φᵛ a b | φᵛ-single a b
... | _ | single _ = ⊕-below p q

-- On the ordinals.

𝟘 : O
𝟘 = ⟨ 𝟎 ∣ 𝟎 ⟩

φ : O → O → O
φ α β = ⟨ φᵛ (term α) (term β) ∣ φᵛ-normal (normal α) (normal β) ⟩

ω^⟨_⟩ : O → O
ω^⟨ α ⟩ = φ 𝟘 α

𝟙 : O
𝟙 = ω^⟨ 𝟘 ⟩

ω : O
ω = ω^⟨ 𝟙 ⟩

ε₀ : O
ε₀ = φ 𝟙 𝟘

_⊕_ : O → O → O
α ⊕ β = ⟨ term α ⊕ᵛ term β ∣ ⊕-normal (normal α) (normal β) ⟩

𝟘≤ : 𝟘 ≤ α
𝟘≤ = le 𝟎≤

𝟘<φ : 𝟘 < φ α β
𝟘<φ {α} {β} = lt (𝟎<φᵛ (term α) (term β))
  where
    𝟎<φᵛ : ∀ a b → 𝟎 <ᵛ φᵛ a b
    𝟎<φᵛ a b with φᵛ a b | φᵛ-single a b
    ... | _ | single _ = zero<

-- The fixed-point law: φ(α, φ(β, γ)) = φ(β, γ) when α < β.
φ-fixed : α < β → φ α (φ β γ) ≈ φ β γ
φ-fixed {γ = γ} (lt p) = φᵛ-fixed {b₁ = term γ} p

-- Strictly monotone in the second argument.
φ-mono₂ : β < β′ → φ α β < φ α β′
φ-mono₂ {α = α} (lt p) = lt (φᵛ-mono₂ {a = term α} p)

-- Monotone in the first argument.
φ-mono₁ : α < α′ → φ α β ≤ φ α′ β
φ-mono₁ {β = β} (lt p) = le (φᵛ-mono₁ {b = term β} p)

-- Strictly, once β is below φ(α′, β′).
φ-<-fst : α < α′ → β < φ α′ β′ → φ α β < φ α′ β′
φ-<-fst {β′ = β′} (lt p) (lt q) = lt (φᵛ-<-fst {b′ = term β′} p q)

≤φ : β ≤ φ α β
≤φ {β} {α} = le (≤φᵛ (term α) (term β))

<φ : α < φ α β
<φ {α} {β} = lt (<φᵛ (term α) (term β))

φ-closed : γ < φ α β → δ < φ α β → γ ⊕ δ < φ α β
φ-closed {α = α} {β} (lt p) (lt q) = lt (φᵛ-closed {a = term α} {term β} p q)

≤⊕ : ∀ α β → α ≤ α ⊕ β
≤⊕ α β = le (≤⊕ᵛ (term α) (term β))

⊕≤ : ∀ α β → β ≤ α ⊕ β
⊕≤ α β = le (⊕≤ᵛ (normal α) (normal β))

⊕-monoʳ : ∀ α → β < γ → α ⊕ β < α ⊕ γ
⊕-monoʳ α (lt p) = lt (⊕-mono (term α) p)

<⊕𝟙 : ∀ α → α < α ⊕ 𝟙
<⊕𝟙 α = lt (subst (_<ᵛ term α ⊕ᵛ φ⟨ 𝟎 , 𝟎 ⟩) (⊕-𝟎 (term α)) (⊕-mono (term α) zero<))

ω^-mono : α < β → ω^⟨ α ⟩ < ω^⟨ β ⟩
ω^-mono = φ-mono₂

ω^-closed : α < ω^⟨ γ ⟩ → β < ω^⟨ γ ⟩ → α ⊕ β < ω^⟨ γ ⟩
ω^-closed {γ = γ} = φ-closed {α = 𝟘} {γ}

-- Every φ(α, β) with α > 0 is an ε-number.
ω^-fixed : 𝟘 < α → ω^⟨ φ α β ⟩ ≈ φ α β
ω^-fixed {β = β} = φ-fixed {γ = β}
