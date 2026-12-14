{-# OPTIONS --safe #-}

-- The ordinals below ε₀ among those below Γ₀.
--
-- A Cantor normal form ω^ a + b is the Veblen normal form φ(0, a) + b.
-- The embedding keeps and reflects the order, sums and ω^, lands below
-- ε₀ = φ(1, 0), and reaches every ordinal below it.
module Shared.Ordinals.VeblenCantor where

open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Relation.Nullary using (yes; no)

import Shared.Ordinals.Cantor as C
open C using (Cnf; ω^_+_; _<ᶜ_; _≤ᶜ_; _⊕ᶜ_)
open import Shared.Ordinals.Veblen as Veblen
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic

private
  variable
    a b : Cnf
    u v : T

fromCnf : Cnf → T
fromCnf C.𝟎 = 𝟎
fromCnf (ω^ a + b) = φ⟨ 𝟎 , fromCnf a ⟩+ fromCnf b

fromCnf-mono : a <ᶜ b → fromCnf a <ᵛ fromCnf b
fromCnf-mono C.zero< = zero<
fromCnf-mono (C.head< p) = head< (snd< (fromCnf-mono p))
fromCnf-mono (C.tail< p) = tail< (fromCnf-mono p)

fromCnf-reflect : fromCnf a <ᵛ fromCnf b → a <ᶜ b
fromCnf-reflect {a} {b} p with C.compare a b
... | C.less q = q
... | C.same refl = ⊥-elim (<ᵛ-irrefl (fromCnf a) p)
... | C.more q = ⊥-elim (<ᵛ-asym p (fromCnf-mono q))

fromCnf-injective : fromCnf a ≡ fromCnf b → a ≡ b
fromCnf-injective {a} {b} e with C.compare a b
... | C.less q = ⊥-elim (<ᵛ-irrefl (fromCnf b) (subst (_<ᵛ fromCnf b) e (fromCnf-mono q)))
... | C.same e′ = e′
... | C.more q = ⊥-elim (<ᵛ-irrefl (fromCnf b) (subst (fromCnf b <ᵛ_) e (fromCnf-mono q)))

private
  unfixed₀ : ∀ a → Unfixed 𝟎 (fromCnf a)
  unfixed₀ C.𝟎 = zero
  unfixed₀ (ω^ _ + C.𝟎) = low (inj₂ refl)
  unfixed₀ (ω^ _ + (ω^ _ + _)) = sum

  lead-bound : ∀ b → C.exp b ≤ᶜ a → lead (fromCnf b) ≤ᵛ φ⟨ 𝟎 , fromCnf a ⟩
  lead-bound C.𝟎 _ = 𝟎≤
  lead-bound (ω^ _ + _) (inj₁ p) = inj₁ (head< (snd< (fromCnf-mono p)))
  lead-bound (ω^ _ + _) (inj₂ refl) = inj₂ refl

fromCnf-normal : C.Normal a → Normal (fromCnf a)
fromCnf-normal C.𝟎 = 𝟎
fromCnf-normal {ω^ a + b} (C.ω^ n + m [ e ]) =
  φ⟨ 𝟎 , fromCnf-normal n ⟩+ fromCnf-normal m [ unfixed₀ a , lead-bound b e ]

ε₀ᵛ : T
ε₀ᵛ = φ⟨ φ⟨ 𝟎 , 𝟎 ⟩ , 𝟎 ⟩

fromCnf-below : ∀ a → fromCnf a <ᵛ ε₀ᵛ
fromCnf-below C.𝟎 = zero<
fromCnf-below (ω^ a + _) = head< (fst< zero< (fromCnf-below a))

private
  below-one : u <ᵛ φ⟨ 𝟎 , 𝟎 ⟩ → u ≡ 𝟎
  below-one zero< = refl
  below-one (head< (arg< ()))
  below-one (head< (fst< () _))
  below-one (head< (snd< ()))
  below-one (tail< ())

  -- Below φ(0, v), a term φ(0, u) has u < v.
  second : φ⟨ 𝟎 , u ⟩ <ᵛ φ⟨ 𝟎 , v ⟩ → u <ᵛ v
  second (head< (arg< p)) = <ᵛ-trans (<φ-snd _) p
  second (head< arg≡) = <φ-snd _
  second (head< (fst< () _))
  second (head< (snd< p)) = p
  second (tail< ())

  below-ε₀ : lead u ≤ᵛ φ⟨ 𝟎 , v ⟩ → v <ᵛ ε₀ᵛ → u <ᵛ ε₀ᵛ
  below-ε₀ {𝟎} _ _ = zero<
  below-ε₀ {φ⟨ _ , _ ⟩+ _} (inj₁ p) q = retail (<ᵛ-trans p (head< (fst< zero< q)))
  below-ε₀ {φ⟨ _ , _ ⟩+ _} (inj₂ refl) q = head< (fst< zero< q)

  exp-bound : ∀ b → lead (fromCnf b) ≤ᵛ φ⟨ 𝟎 , fromCnf a ⟩ → C.exp b ≤ᶜ a
  exp-bound C.𝟎 _ = C.𝟎≤
  exp-bound (ω^ _ + _) (inj₁ p) = inj₁ (fromCnf-reflect (second p))
  exp-bound (ω^ _ + _) (inj₂ e) = inj₂ (fromCnf-injective (cong arg₂ e))
    where
      arg₂ : T → T
      arg₂ 𝟎 = 𝟎
      arg₂ (φ⟨ _ , y ⟩+ _) = y

-- Every normal term below ε₀ comes from a Cantor normal form.
fromCnf-onto : ∀ {x} → Normal x → x <ᵛ ε₀ᵛ → Σ Cnf λ a → C.Normal a × fromCnf a ≡ x
fromCnf-onto 𝟎 _ = C.𝟎 , C.𝟎 , refl
fromCnf-onto φ⟨ na , nb ⟩+ nc [ _ , l ] (head< (fst< p q)) with below-one p
fromCnf-onto φ⟨ 𝟎 , nb ⟩+ nc [ _ , l ] (head< (fst< p q)) | refl
  with fromCnf-onto nb q | fromCnf-onto nc (below-ε₀ l q)
... | a , n , refl | b , m , refl = ω^ a + b , C.ω^ n + m [ exp-bound b l ] , refl
fromCnf-onto _ (head< (arg< ()))
fromCnf-onto _ (head< (snd< ()))
fromCnf-onto _ (tail< ())

fromCnf-⊕ : ∀ a b → fromCnf (a ⊕ᶜ b) ≡ fromCnf a ⊕ᵛ fromCnf b
fromCnf-⊕ C.𝟎 b = refl
fromCnf-⊕ (ω^ a₁ + a₂) b with a₁ C.<? C.exp b | φ⟨ 𝟎 , fromCnf a₁ ⟩ <ᵛ? lead (fromCnf b)
... | yes _ | yes _ = refl
... | no _ | no _ = cong (φ⟨ 𝟎 , fromCnf a₁ ⟩+_) (fromCnf-⊕ a₂ b)
... | yes p | no ¬q = ⊥-elim (¬q (lead-of b p))
  where
    lead-of : ∀ b → a₁ <ᶜ C.exp b → φ⟨ 𝟎 , fromCnf a₁ ⟩ <ᵛ lead (fromCnf b)
    lead-of (ω^ _ + _) p = head< (snd< (fromCnf-mono p))
... | no ¬p | yes q = ⊥-elim (¬p (exp-of b q))
  where
    exp-of : ∀ b → φ⟨ 𝟎 , fromCnf a₁ ⟩ <ᵛ lead (fromCnf b) → a₁ <ᶜ C.exp b
    exp-of (ω^ _ + _) q = fromCnf-reflect (second q)

-- On the ordinals.

fromCantor : C.O → O
fromCantor α = ⟨ fromCnf (C.cnf α) ∣ fromCnf-normal (C.normal α) ⟩

private
  variable
    α β : C.O

fromCantor-< : α C.< β → fromCantor α < fromCantor β
fromCantor-< (C.lt p) = lt (fromCnf-mono p)

fromCantor-<⁻ : fromCantor α < fromCantor β → α C.< β
fromCantor-<⁻ (lt p) = C.lt (fromCnf-reflect p)

fromCantor-below : ∀ α → fromCantor α < ε₀
fromCantor-below α = lt (fromCnf-below (C.cnf α))

fromCantor-onto : ∀ γ → γ < ε₀ → Σ C.O λ α → fromCantor α ≈ γ
fromCantor-onto γ (lt p) with fromCnf-onto (normal γ) p
... | a , n , e = C.⟨ a ∣ n ⟩ , e

fromCantor-⊕ : ∀ α β → fromCantor (α C.⊕ β) ≈ fromCantor α ⊕ fromCantor β
fromCantor-⊕ α β = fromCnf-⊕ (C.cnf α) (C.cnf β)

fromCantor-ω^ : ∀ α → fromCantor C.ω^⟨ α ⟩ ≈ ω^⟨ fromCantor α ⟩
fromCantor-ω^ α = ω^-first (C.cnf α)
  where
    ω^-first : ∀ a → φ⟨ 𝟎 , fromCnf a ⟩ ≡ φᵛ 𝟎 (fromCnf a)
    ω^-first C.𝟎 = refl
    ω^-first (ω^ _ + C.𝟎) = refl
    ω^-first (ω^ _ + (ω^ _ + _)) = refl
