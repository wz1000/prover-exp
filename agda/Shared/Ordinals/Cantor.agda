{-# OPTIONS --safe #-}

-- The ordinals below ε₀, in Cantor normal form.
--
-- A term ω^ a + b is read as ω to the a, plus b. Terms are compared
-- first by their exponent and then by what is added; on every term this
-- is a strict order that can be decided, and on the terms in normal
-- form, where the exponents do not increase, it is well-founded. The
-- ordinals are the terms in normal form.
module Shared.Ordinals.Cantor where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ⁿ_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

infixr 6 ω^_+_
infix 4 _<ᶜ_ _≤ᶜ_ _<_ _≤_
infixl 6 _⊕ᶜ_ _⊕_

data Cnf : Set where
  𝟎 : Cnf
  ω^_+_ : Cnf → Cnf → Cnf

private
  variable
    a b c d : Cnf

data _<ᶜ_ : Cnf → Cnf → Set where
  zero< : 𝟎 <ᶜ ω^ a + b
  head< : a <ᶜ c → ω^ a + b <ᶜ ω^ c + d
  tail< : b <ᶜ d → ω^ a + b <ᶜ ω^ a + d

_≤ᶜ_ : Cnf → Cnf → Set
a ≤ᶜ b = a <ᶜ b ⊎ a ≡ b

<ᶜ-trans : a <ᶜ b → b <ᶜ c → a <ᶜ c
<ᶜ-trans zero< (head< _) = zero<
<ᶜ-trans zero< (tail< _) = zero<
<ᶜ-trans (head< p) (head< q) = head< (<ᶜ-trans p q)
<ᶜ-trans (head< p) (tail< _) = head< p
<ᶜ-trans (tail< _) (head< q) = head< q
<ᶜ-trans (tail< p) (tail< q) = tail< (<ᶜ-trans p q)

<ᶜ-irrefl : ¬ (a <ᶜ a)
<ᶜ-irrefl (head< p) = <ᶜ-irrefl p
<ᶜ-irrefl (tail< p) = <ᶜ-irrefl p

<ᶜ-≤ᶜ : a <ᶜ b → b ≤ᶜ c → a <ᶜ c
<ᶜ-≤ᶜ p (inj₁ q) = <ᶜ-trans p q
<ᶜ-≤ᶜ p (inj₂ refl) = p

≤ᶜ-<ᶜ : a ≤ᶜ b → b <ᶜ c → a <ᶜ c
≤ᶜ-<ᶜ (inj₁ p) q = <ᶜ-trans p q
≤ᶜ-<ᶜ (inj₂ refl) q = q

≤ᶜ-trans : a ≤ᶜ b → b ≤ᶜ c → a ≤ᶜ c
≤ᶜ-trans p (inj₁ q) = inj₁ (≤ᶜ-<ᶜ p q)
≤ᶜ-trans p (inj₂ refl) = p

𝟎≤ : 𝟎 ≤ᶜ a
𝟎≤ {𝟎} = inj₂ refl
𝟎≤ {ω^ _ + _} = inj₁ zero<

data Order (a b : Cnf) : Set where
  less : a <ᶜ b → Order a b
  same : a ≡ b → Order a b
  more : b <ᶜ a → Order a b

compare : ∀ a b → Order a b
compare 𝟎 𝟎 = same refl
compare 𝟎 (ω^ _ + _) = less zero<
compare (ω^ _ + _) 𝟎 = more zero<
compare (ω^ a + b) (ω^ c + d) with compare a c
... | less p = less (head< p)
... | more p = more (head< p)
... | same refl with compare b d
...   | less q = less (tail< q)
...   | same refl = same refl
...   | more q = more (tail< q)

_<?_ : ∀ a b → Dec (a <ᶜ b)
a <? b with compare a b
... | less p = yes p
... | same refl = no <ᶜ-irrefl
... | more p = no λ q → <ᶜ-irrefl (<ᶜ-trans p q)

not< : ¬ (a <ᶜ b) → b ≤ᶜ a
not< {a} {b} n with compare a b
... | less p = ⊥-elim (n p)
... | same refl = inj₂ refl
... | more p = inj₁ p

-- The leading exponent.
exp : Cnf → Cnf
exp 𝟎 = 𝟎
exp (ω^ a + _) = a

exp-mono : a <ᶜ b → exp a ≤ᶜ exp b
exp-mono zero< = 𝟎≤
exp-mono (head< p) = inj₁ p
exp-mono (tail< _) = inj₂ refl

below-exp : a <ᶜ exp c → ω^ a + b <ᶜ c
below-exp {c = ω^ _ + _} p = head< p

data Normal : Cnf → Set where
  𝟎 : Normal 𝟎
  ω^_+_[_] : Normal a → Normal b → exp b ≤ᶜ a → Normal (ω^ a + b)

-- What is added is less than the whole.
tail-below : Normal (ω^ a + b) → b <ᶜ ω^ a + b
tail-below (ω^ _ + 𝟎 [ _ ]) = zero<
tail-below (ω^ _ + (ω^ _ + _ [ _ ]) [ inj₁ p ]) = head< p
tail-below (ω^ _ + n@(ω^ _ + _ [ _ ]) [ inj₂ refl ]) = tail< (tail-below n)

-- Addition: the terms on the left with an exponent below the leading
-- one on the right are absorbed.
_⊕ᶜ_ : Cnf → Cnf → Cnf
𝟎 ⊕ᶜ b = b
(ω^ a + a′) ⊕ᶜ b with a <? exp b
... | yes _ = b
... | no _ = ω^ a + (a′ ⊕ᶜ b)

⊕-𝟎 : a ⊕ᶜ 𝟎 ≡ a
⊕-𝟎 {𝟎} = refl
⊕-𝟎 {ω^ a + a′} with a <? 𝟎
... | no _ = cong (ω^ a +_) ⊕-𝟎

⊕-mono : b <ᶜ c → a ⊕ᶜ b <ᶜ a ⊕ᶜ c
⊕-mono {a = 𝟎} p = p
⊕-mono {b} {c} {ω^ a + a′} p with a <? exp b | a <? exp c
... | yes _ | yes _ = p
... | yes q | no r = ⊥-elim (r (<ᶜ-≤ᶜ q (exp-mono p)))
... | no _ | yes r = below-exp r
... | no _ | no _ = tail< (⊕-mono {a = a′} p)

≤-⊕ : a ≤ᶜ a ⊕ᶜ b
≤-⊕ {𝟎} = 𝟎≤
≤-⊕ {ω^ a + a′} {b} with a <? exp b
... | yes q = inj₁ (below-exp q)
... | no _ with ≤-⊕ {a′} {b}
...   | inj₁ p = inj₁ (tail< p)
...   | inj₂ p = inj₂ (cong (ω^ a +_) p)

private
  ⊕-≤-step : ∀ {a a′} → Normal b → exp b ≤ᶜ a → b ≤ᶜ a′ ⊕ᶜ b → b ≤ᶜ ω^ a + (a′ ⊕ᶜ b)
  ⊕-≤-step 𝟎 _ _ = 𝟎≤
  ⊕-≤-step (ω^ _ + _ [ _ ]) (inj₁ p) _ = inj₁ (head< p)
  ⊕-≤-step n@(ω^ _ + _ [ _ ]) (inj₂ refl) ih = inj₁ (tail< (<ᶜ-≤ᶜ (tail-below n) ih))

⊕-≤ : Normal b → b ≤ᶜ a ⊕ᶜ b
⊕-≤ {a = 𝟎} n = inj₂ refl
⊕-≤ {b} {ω^ a + a′} n with a <? exp b
... | yes _ = inj₂ refl
... | no r = ⊕-≤-step {a′ = a′} n (not< r) (⊕-≤ {a = a′} n)

-- Below a power of ω, sums stay below it.
⊕-below : a <ᶜ ω^ c + 𝟎 → b <ᶜ ω^ c + 𝟎 → a ⊕ᶜ b <ᶜ ω^ c + 𝟎
⊕-below {𝟎} p q = q
⊕-below {ω^ a + a′} {b = b} (head< p) q with a <? exp b
... | yes _ = q
... | no _ = head< p

exp-⊕ : ∀ a b → (exp (a ⊕ᶜ b) ≡ exp a) ⊎ (exp (a ⊕ᶜ b) ≡ exp b)
exp-⊕ 𝟎 b = inj₂ refl
exp-⊕ (ω^ a + a′) b with a <? exp b
... | yes _ = inj₂ refl
... | no _ = inj₁ refl

⊕-normal : Normal a → Normal b → Normal (a ⊕ᶜ b)
⊕-normal 𝟎 m = m
⊕-normal {ω^ a + a′} {b} (ω^ n + n′ [ p ]) m with a <? exp b
... | yes _ = m
... | no r = ω^ n + ⊕-normal n′ m [ bound (exp-⊕ a′ b) ]
  where
    bound : (exp (a′ ⊕ᶜ b) ≡ exp a′) ⊎ (exp (a′ ⊕ᶜ b) ≡ exp b) → exp (a′ ⊕ᶜ b) ≤ᶜ a
    bound (inj₁ eq) = subst (_≤ᶜ a) (sym eq) p
    bound (inj₂ eq) = subst (_≤ᶜ a) (sym eq) (not< r)

-- Well-founded on the terms in normal form.

_<ᴺ_ : Cnf → Cnf → Set
a <ᴺ b = Normal a × a <ᶜ b

private
  nothing-below : Acc _<ᴺ_ 𝟎
  nothing-below = acc λ { (_ , ()) }

  below-power : Normal (ω^ a + b) → a <ᶜ c → b <ᶜ ω^ c + 𝟎
  below-power (ω^ _ + 𝟎 [ _ ]) p = zero<
  below-power (ω^ _ + (ω^ _ + _ [ _ ]) [ q ]) p = head< (≤ᶜ-<ᶜ q p)

  Below : Cnf → Set
  Below a = ∀ {c} → c <ᴺ a → Acc _<ᴺ_ c

  -- ω^ a + b, from a and b.
  mutual
    power : Acc _<ᴺ_ a → Acc _<ᴺ_ b → Acc _<ᴺ_ (ω^ a + b)
    power (acc ra) b = over ra b

    over : Below a → Acc _<ᴺ_ b → Acc _<ᴺ_ (ω^ a + b)
    over ra (acc rb) = acc λ { (n , p) → lesser ra rb n p }

    lesser : Below a → Below b → Normal c → c <ᶜ ω^ a + b → Acc _<ᴺ_ c
    lesser ra rb 𝟎 _ = nothing-below
    lesser ra rb n (head< p) = under ra n (head< p)
    lesser ra rb (ω^ _ + n₂ [ _ ]) (tail< p) = over ra (rb (n₂ , p))

    -- Everything below ω^ a.
    under : Below a → Normal c → c <ᶜ ω^ a + 𝟎 → Acc _<ᴺ_ c
    under ra 𝟎 _ = nothing-below
    under ra n@(ω^ n₁ + n₂ [ _ ]) (head< p) = power (ra (n₁ , p)) (under ra n₂ (below-power n p))

  accessible : Normal a → Acc _<ᴺ_ a
  accessible 𝟎 = nothing-below
  accessible (ω^ n + m [ _ ]) = power (accessible n) (accessible m)

  finᶜ : ℕ → Cnf
  finᶜ zero = 𝟎
  finᶜ (suc k) = ω^ 𝟎 + finᶜ k

  fin-normal : ∀ k → Normal (finᶜ k)
  fin-normal zero = 𝟎
  fin-normal (suc zero) = ω^ 𝟎 + 𝟎 [ inj₂ refl ]
  fin-normal (suc (suc k)) = ω^ 𝟎 + fin-normal (suc k) [ inj₂ refl ]

  finᶜ-mono : ∀ {j k} → j <ⁿ k → finᶜ j <ᶜ finᶜ k
  finᶜ-mono {zero} {suc k} _ = zero<
  finᶜ-mono {suc j} {suc k} (s≤s p) = tail< (finᶜ-mono p)

-- The ordinals.

record O : Set where
  constructor ⟨_∣_⟩
  field
    cnf : Cnf
    normal : Normal cnf

open O public

record _<_ (α β : O) : Set where
  constructor lt
  field
    below : cnf α <ᶜ cnf β

record _≤_ (α β : O) : Set where
  constructor le
  field
    at-most : cnf α ≤ᶜ cnf β

private
  variable
    α β γ δ : O

wf : WellFounded _<_
wf ⟨ a ∣ n ⟩ = up (accessible n) n
  where
    up : ∀ {a} → Acc _<ᴺ_ a → (n : Normal a) → Acc _<_ ⟨ a ∣ n ⟩
    up (acc r) _ = acc λ { {⟨ b ∣ m ⟩} (lt p) → up (r (m , p)) m }

𝟘 : O
𝟘 = ⟨ 𝟎 ∣ 𝟎 ⟩

ω^⟨_⟩ : O → O
ω^⟨ ⟨ a ∣ n ⟩ ⟩ = ⟨ ω^ a + 𝟎 ∣ ω^ n + 𝟎 [ 𝟎≤ ] ⟩

𝟙 : O
𝟙 = ω^⟨ 𝟘 ⟩

ω : O
ω = ω^⟨ 𝟙 ⟩

_⊕_ : O → O → O
α ⊕ β = ⟨ cnf α ⊕ᶜ cnf β ∣ ⊕-normal (normal α) (normal β) ⟩

fin : ℕ → O
fin k = ⟨ finᶜ k ∣ fin-normal k ⟩

-- What the analysis asks of them.

<-trans : α < β → β < γ → α < γ
<-trans (lt p) (lt q) = lt (<ᶜ-trans p q)

<-≤ : α < β → β ≤ γ → α < γ
<-≤ (lt p) (le q) = lt (<ᶜ-≤ᶜ p q)

≤-< : α ≤ β → β < γ → α < γ
≤-< (le p) (lt q) = lt (≤ᶜ-<ᶜ p q)

≤-trans : α ≤ β → β ≤ γ → α ≤ γ
≤-trans (le p) (le q) = le (≤ᶜ-trans p q)

≤-refl : α ≤ α
≤-refl = le (inj₂ refl)

<⇒≤ : α < β → α ≤ β
<⇒≤ (lt p) = le (inj₁ p)

<-irrefl : ¬ (α < α)
<-irrefl (lt p) = <ᶜ-irrefl p

𝟘≤ : 𝟘 ≤ α
𝟘≤ = le 𝟎≤

≤⊕ : ∀ α β → α ≤ α ⊕ β
≤⊕ α β = le (≤-⊕ {cnf α} {cnf β})

⊕≤ : ∀ α β → β ≤ α ⊕ β
⊕≤ α β = le (⊕-≤ {a = cnf α} (normal β))

⊕-monoʳ : ∀ α → β < γ → α ⊕ β < α ⊕ γ
⊕-monoʳ α (lt p) = lt (⊕-mono {a = cnf α} p)

<⊕𝟙 : ∀ α → α < α ⊕ 𝟙
<⊕𝟙 α = lt (subst (λ x → x <ᶜ cnf α ⊕ᶜ (ω^ 𝟎 + 𝟎)) ⊕-𝟎 (⊕-mono {a = cnf α} zero<))

ω^-mono : α < β → ω^⟨ α ⟩ < ω^⟨ β ⟩
ω^-mono (lt p) = lt (head< p)

ω^-sum : α < ω^⟨ γ ⟩ → β < ω^⟨ γ ⟩ → α ⊕ β < ω^⟨ γ ⟩
ω^-sum (lt p) (lt q) = lt (⊕-below p q)

fin<ω : ∀ k → fin k < ω
fin<ω zero = lt zero<
fin<ω (suc k) = lt (head< zero<)

fin-mono : ∀ {j k} → j <ⁿ k → fin j < fin k
fin-mono p = lt (finᶜ-mono p)

ω² : O
ω² = ω^⟨ fin 2 ⟩

𝟙<ω : 𝟙 < ω
𝟙<ω = lt (head< zero<)

ω<ω² : ω < ω²
ω<ω² = lt (head< (tail< zero<))

