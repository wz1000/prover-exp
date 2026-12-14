{-# OPTIONS --safe #-}

-- The arithmetic of predicative cut elimination.
--
-- Eliminating the cuts of ranks from β up to β + ω^ρ in a derivation of
-- height α leaves a derivation of height φ(ρ, α) with cuts below β: by
-- induction on ρ, inside it on α. The heights of the premises stay below
-- φ(ρ, α), and so does that of a cut on them when ρ > 0. A cut of rank σ
-- in the interval leaves cuts below σ + 1 = β + ω^ρ₁ + ⋯ + ω^ρₖ with
-- every ρᵢ < ρ; they are removed from the right by the induction
-- hypothesis for ρₖ, …, ρ₁, raising a height h to φ(ρ₁, ⋯ φ(ρₖ, h)),
-- which stays below φ(ρ, α) since φ(ρ, α) is a fixed point of each
-- φ(ρᵢ, ·). For ρ = 0, φ(0, α) = ω^α and a cut of rank below β + 1 has
-- rank at most β. These are the facts about the notations that this
-- calls; VeblenPredicative puts them together.
module Shared.ProofTheory.VeblenElimination where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; ¬_)

open import Shared.Ordinals.Veblen as Veblen
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic

private
  variable
    a b c t x y z : T
    α β γ δ ρ ρ₀ σ τ : O
    ρs : List O

-- Sums of normal forms.

private
  ⊕-absorb : φ⟨ a , b ⟩ <ᵛ lead y → (φ⟨ a , b ⟩+ c) ⊕ᵛ y ≡ y
  ⊕-absorb {a} {b} {y} p with φ⟨ a , b ⟩ <ᵛ? lead y
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p p)

  ⊕-keep : ¬ φ⟨ a , b ⟩ <ᵛ lead y → (φ⟨ a , b ⟩+ c) ⊕ᵛ y ≡ φ⟨ a , b ⟩+ (c ⊕ᵛ y)
  ⊕-keep {a} {b} {y} ¬p with φ⟨ a , b ⟩ <ᵛ? lead y
  ... | yes p = ⊥-elim (¬p p)
  ... | no _ = refl

  ⊕-gone : lead y <ᵛ lead z → y ⊕ᵛ z ≡ z
  ⊕-gone {𝟎} _ = refl
  ⊕-gone {φ⟨ _ , _ ⟩+ _} p = ⊕-absorb p

  lead-⊕-≥ : ∀ y z → lead y ≤ᵛ lead (y ⊕ᵛ z)
  lead-⊕-≥ 𝟎 z = 𝟎≤
  lead-⊕-≥ (φ⟨ a , b ⟩+ c) z with φ⟨ a , b ⟩ <ᵛ? lead z
  ... | yes p = inj₁ p
  ... | no _ = inj₂ refl

  lead-≤ : x ≤ᵛ y → lead x ≤ᵛ lead y
  lead-≤ (inj₁ p) = lead-mono p
  lead-≤ (inj₂ refl) = inj₂ refl

⊕-assocᵛ : Normal x → Normal y → (x ⊕ᵛ y) ⊕ᵛ z ≡ x ⊕ᵛ (y ⊕ᵛ z)
⊕-assocᵛ 𝟎 _ = refl
⊕-assocᵛ {φ⟨ a , b ⟩+ c} {y} {z} n@(φ⟨ _ , _ ⟩+ nc [ _ , _ ]) m with φ⟨ a , b ⟩ <ᵛ? lead y
... | yes p = sym (⊕-absorb (<ᵛ-≤ᵛ p (lead-⊕-≥ y z)))
... | no ¬p with φ⟨ a , b ⟩ <ᵛ? lead z
...   | yes q = sym (trans (cong ((φ⟨ a , b ⟩+ c) ⊕ᵛ_) gone) (⊕-absorb q))
  where
    gone : y ⊕ᵛ z ≡ z
    gone = ⊕-gone (≤ᵛ-<ᵛ (not< (lead-normal n) (lead-normal m) ¬p) q)
...   | no ¬q = trans (cong (φ⟨ a , b ⟩+_) (⊕-assocᵛ nc m)) (sym (⊕-keep ¬r))
  where
    ¬r : ¬ φ⟨ a , b ⟩ <ᵛ lead (y ⊕ᵛ z)
    ¬r r with lead-⊕ y z
    ... | inj₁ e = ¬p (subst (φ⟨ a , b ⟩ <ᵛ_) e r)
    ... | inj₂ e = ¬q (subst (φ⟨ a , b ⟩ <ᵛ_) e r)

-- What is left of y above x.
minus : Normal x → Normal y → x ≤ᵛ y → Σ T λ t → Normal t × t ≤ᵛ y × y ≡ x ⊕ᵛ t
minus {x} _ _ (inj₂ refl) = 𝟎 , 𝟎 , 𝟎≤ , sym (⊕-𝟎 x)
minus 𝟎 m (inj₁ zero<) = _ , m , inj₂ refl , refl
minus _ m (inj₁ (head< p)) = _ , m , inj₂ refl , sym (⊕-absorb (head< p))
minus {φ⟨ a , b ⟩+ c} φ⟨ _ , _ ⟩+ nc [ _ , _ ] m@(φ⟨ _ , _ ⟩+ nd [ _ , l ]) (inj₁ (tail< q))
  with minus nc nd (inj₁ q)
... | t , nt , t≤d , e =
  t , nt , inj₁ (≤ᵛ-<ᵛ t≤d (tail-below m)) , trans (cong (φ⟨ a , b ⟩+_) e) (sym (⊕-keep ¬r))
  where
    ¬r : ¬ φ⟨ a , b ⟩ <ᵛ lead t
    ¬r r = <ᵛ-irrefl _ (<ᵛ-≤ᵛ r (≤ᵛ-trans (lead-≤ t≤d) l))

⊕-cancel : ∀ x → Normal y → Normal z → x ⊕ᵛ y <ᵛ x ⊕ᵛ z → y <ᵛ z
⊕-cancel x m k p with compare m k
... | less q = q
... | same refl = ⊥-elim (<ᵛ-irrefl _ p)
... | more q = ⊥-elim (<ᵛ-asym p (⊕-mono x q))

-- Every term is a sum of powers of ω.

-- φ(a, b) = ω^(logω a b).
logω : T → T → T
logω 𝟎 b = b
logω a@(φ⟨ _ , _ ⟩+ _) b = φ⟨ a , b ⟩

private
  ω^-logω : Normal a → Unfixed a b → φᵛ 𝟎 (logω a b) ≡ φ⟨ a , b ⟩
  ω^-logω 𝟎 zero = refl
  ω^-logω 𝟎 sum = refl
  ω^-logω 𝟎 (low (inj₂ refl)) = refl
  ω^-logω 𝟎 (low (inj₁ ()))
  ω^-logω φ⟨ _ , _ ⟩+ _ [ _ , _ ] _ = φᵛ-at-fixed zero<

  logω-normal : Normal a → Normal b → Unfixed a b → Normal (logω a b)
  logω-normal 𝟎 nb _ = nb
  logω-normal na@(φ⟨ _ , _ ⟩+ _ [ _ , _ ]) nb u = φ⟨ na , nb ⟩+ 𝟎 [ u , 𝟎≤ ]

  logω-below : ∀ r → φ⟨ a , b ⟩ <ᵛ φᵛ 𝟎 r → logω a b <ᵛ r
  logω-below {a} {b} r p with φᵛ 𝟎 r | view 𝟎 r | a
  ... | _ | fixed _ | 𝟎 = <ᵛ-trans (<φ-snd b) p
  ... | _ | fixed _ | φ⟨ _ , _ ⟩+ _ = p
  ... | _ | moved f | a′ = under a′ (heads p)
    where
      under : ∀ a′ → ⟨ a′ , b ⟩≺⟨ 𝟎 , r ⟩ → logω a′ b <ᵛ r
      under 𝟎 (arg< q) = <ᵛ-trans (<φ-snd b) q
      under (φ⟨ _ , _ ⟩+ _) (arg< q) = q
      under 𝟎 arg≡ = <φ-snd b
      under (φ⟨ _ , _ ⟩+ _) arg≡ = ⊥-elim (f refl zero<)
      under _ (snd< q) = q

-- ω^ρ₁ + ⋯ + ω^ρₖ.
Σω : List O → O
Σω [] = 𝟘
Σω (ρ ∷ ρs) = ω^⟨ ρ ⟩ ⊕ Σω ρs

-- Below ω^r, a term is a sum of powers ω^ρᵢ with every ρᵢ < r.
powers : ∀ r → Normal t → t <ᵛ φᵛ 𝟎 r →
         Σ (List O) λ ρs → All (λ ε → term ε <ᵛ r) ρs × t ≡ term (Σω ρs)
powers r 𝟎 _ = [] , [] , refl
powers r n@(φ⟨ na , nb ⟩+ nc [ u , l ]) p
  with powers r nc (<ᵛ-trans (tail-below n) p)
... | ρs , below , e = ⟨ _ ∣ logω-normal na nb u ⟩ ∷ ρs , logω-below r head ∷ below , eq
  where
    head = ≤ᵛ-<ᵛ (lead≤ _) p
    eq = sym (trans (cong (_⊕ᵛ term (Σω ρs)) (ω^-logω na u))
                    (trans (cong (φ⟨ _ , _ ⟩ ⊕ᵛ_) (sym e))
                           (⊕-keep λ q → <ᵛ-irrefl _ (<ᵛ-≤ᵛ q l))))

-- On the ordinals.

private
  ≈-< : α < β → β ≈ γ → α < γ
  ≈-< {α} (lt p) e = lt (subst (term α <ᵛ_) e p)

⊕-assoc : ∀ α β γ → (α ⊕ β) ⊕ γ ≈ α ⊕ (β ⊕ γ)
⊕-assoc α β γ = ⊕-assocᵛ (normal α) (normal β)

private
  𝟙-least : ¬ φ⟨ a , b ⟩ <ᵛ φ⟨ 𝟎 , 𝟎 ⟩
  𝟙-least (head< (arg< ()))
  𝟙-least (head< (fst< () _))
  𝟙-least (head< (snd< ()))
  𝟙-least (tail< ())

  𝟙≤ : ∀ a b → φ⟨ 𝟎 , 𝟎 ⟩ ≤ᵛ φ⟨ a , b ⟩
  𝟙≤ 𝟎 𝟎 = inj₂ refl
  𝟙≤ 𝟎 (φ⟨ _ , _ ⟩+ _) = inj₁ (head< (snd< zero<))
  𝟙≤ (φ⟨ _ , _ ⟩+ _) _ = inj₁ (head< (fst< zero< zero<))

  successor : x <ᵛ y → x ⊕ᵛ φ⟨ 𝟎 , 𝟎 ⟩ ≤ᵛ y
  successor (zero< {a} {b} {c}) = ≤ᵛ-trans (𝟙≤ a b) (lead≤ c)
  successor (head< p) = inj₁ (subst (_<ᵛ _) (sym (⊕-keep 𝟙-least)) (head< p))
  successor (tail< q) with successor q
  ... | inj₁ r = inj₁ (subst (_<ᵛ _) (sym (⊕-keep 𝟙-least)) (tail< r))
  ... | inj₂ e = inj₂ (trans (⊕-keep 𝟙-least) (cong (φ⟨ _ , _ ⟩+_) e))

-- Nothing lies strictly between σ and σ + 1.
<⊕𝟙-≤ : τ < σ ⊕ 𝟙 → τ ≤ σ
<⊕𝟙-≤ p = not<-≤ λ { (lt q) → <-irrefl (≤-< (le (successor q)) p) }

-- The heights of the premises.
height-of-premise : β < α → φ ρ β < φ ρ α
height-of-premise = φ-mono₂

-- The height of a cut on premises below φ(ρ, α), with ρ > 0.
height-of-cut : 𝟘 < ρ → γ < φ ρ α → δ < φ ρ α → (γ ⊕ δ) ⊕ 𝟙 < φ ρ α
height-of-cut {ρ} {α = α} p q r =
  φ-closed {α = ρ} {α} (φ-closed {α = ρ} {α} q r) (φ-<-fst {β′ = α} p (𝟘<φ {ρ} {α}))

-- φ(ρ₁, ⋯ φ(ρₖ, γ)).
apply : List O → O → O
apply [] γ = γ
apply (ρ ∷ ρs) γ = φ ρ (apply ρs γ)

-- φ(ρ, α) is a fixed point of φ(ρ₀, ·) for ρ₀ < ρ.
through : ρ₀ < ρ → γ < φ ρ α → φ ρ₀ γ < φ ρ α
through {α = α} p q = ≈-< (φ-mono₂ q) (φ-fixed {γ = α} p)

throughs : All (_< ρ) ρs → γ < φ ρ α → apply ρs γ < φ ρ α
throughs [] q = q
throughs {α = α} (p ∷ ps) q = through {α = α} p (throughs {α = α} ps q)

-- A rank σ from β up to β + ω^ρ is β + ω^ρ₁ + ⋯ + ω^ρₖ with every ρᵢ < ρ.
ranks : β ≤ σ → σ < β ⊕ ω^⟨ ρ ⟩ → Σ (List O) λ ρs → All (_< ρ) ρs × σ ≈ β ⊕ Σω ρs
ranks {β} {σ} {ρ} (le p) (lt q) with minus (normal β) (normal σ) p
... | t , nt , _ , e with powers (term ρ) nt (⊕-cancel (term β) nt (normal ω^⟨ ρ ⟩) (subst (_<ᵛ _) e q))
...   | ρs , below , e′ = ρs , lifted below , trans e (cong (term β ⊕ᵛ_) e′)
  where
    lifted : ∀ {ρs} → All (λ ε → term ε <ᵛ term ρ) ρs → All (_< ρ) ρs
    lifted [] = []
    lifted (p ∷ ps) = lt p ∷ lifted ps

-- So is the rank σ + 1 above a cut of rank σ, when ρ > 0.
rank-of-cut : 𝟘 < ρ → β ≤ σ → σ < β ⊕ ω^⟨ ρ ⟩ → σ ⊕ 𝟙 < β ⊕ ω^⟨ ρ ⟩
rank-of-cut {ρ} {β} {σ} p (le q) (lt r) with minus (normal β) (normal σ) q
... | t , nt , _ , e = lt (subst (_<ᵛ _) (sym step) (⊕-mono (term β) t+1<ω^ρ))
  where
    t<ω^ρ : t <ᵛ term ω^⟨ ρ ⟩
    t<ω^ρ = ⊕-cancel (term β) nt (normal ω^⟨ ρ ⟩) (subst (_<ᵛ _) e r)
    𝟙<ω^ρ : 𝟙 < ω^⟨ ρ ⟩
    𝟙<ω^ρ = φ-mono₂ {α = 𝟘} p
    t+1<ω^ρ : t ⊕ᵛ term 𝟙 <ᵛ term ω^⟨ ρ ⟩
    t+1<ω^ρ = φᵛ-closed {a = 𝟎} {term ρ} t<ω^ρ (_<_.below 𝟙<ω^ρ)
    step : term σ ⊕ᵛ term 𝟙 ≡ term β ⊕ᵛ (t ⊕ᵛ term 𝟙)
    step = trans (cong (_⊕ᵛ term 𝟙) e) (⊕-assocᵛ (normal β) nt)
