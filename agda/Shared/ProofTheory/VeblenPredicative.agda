{-# OPTIONS --safe #-}

open import Shared.Ordinals.Veblen as Veblen using (O)

-- Predicative cut elimination, for any infinitary calculus whose cuts can
-- be reduced.
--
-- A derivation ⊢[ α , ρ ] s of height α has its cuts below rank ρ. Its
-- inferences are rules, with any set of premises (so ω-rules too), and
-- cuts of a rank on two premises. If a cut of rank σ on derivations with
-- cuts below σ can be replaced by a derivation whose height is the sum of
-- theirs, then the cuts of ranks from β up to β + ω^ρ can be eliminated,
-- raising the height α to φ(ρ, α); for ρ = 0 this is ω^α.
module Shared.ProofTheory.VeblenPredicative
  {S : Set}
  (Rule : S → Set)
  (Arity : ∀ {s} → Rule s → Set)
  (premise : ∀ {s} (r : Rule s) → Arity r → S)
  (Cut : O → S → S → S → Set)
  where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (sym; cong)
open import Relation.Nullary using (yes; no)

open import Shared.Ordinals.Veblen as Veblen hiding (O)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic
open import Shared.ProofTheory.VeblenElimination as VeblenElimination

infix 3 ⊢[_,_]_

data ⊢[_,_]_ : O → O → S → Set where
  rule : ∀ {α ρ s} (r : Rule s) (h : Arity r → O) → (∀ i → h i < α) →
         (∀ i → ⊢[ h i , ρ ] premise r i) → ⊢[ α , ρ ] s
  cut : ∀ {α ρ σ α₀ α₁ s₀ s₁ s} → Cut σ s₀ s₁ s → σ < ρ → α₀ < α → α₁ < α →
        ⊢[ α₀ , ρ ] s₀ → ⊢[ α₁ , ρ ] s₁ → ⊢[ α , ρ ] s

private
  variable
    s : S
    α α′ β γ ρ ρ′ : O
    ρs : List O

weaken : α ≤ α′ → ρ ≤ ρ′ → ⊢[ α , ρ ] s → ⊢[ α′ , ρ′ ] s
weaken p q (rule r h hs ds) = rule r h (λ i → <-≤ (hs i) p) (λ i → weaken ≤-refl q (ds i))
weaken p q (cut c σ< a₀ a₁ d₀ d₁) =
  cut c (<-≤ σ< q) (<-≤ a₀ p) (<-≤ a₁ p) (weaken ≤-refl q d₀) (weaken ≤-refl q d₁)

private
  ≈⇒≤ : α ≈ β → α ≤ β
  ≈⇒≤ e = le (inj₂ e)

module Elimination
  (reduce : ∀ {σ α₀ α₁ s₀ s₁ s} → Cut σ s₀ s₁ s →
            ⊢[ α₀ , σ ] s₀ → ⊢[ α₁ , σ ] s₁ → ⊢[ α₀ ⊕ α₁ , σ ] s)
  where

  -- The cuts of rank β removed: the height α becomes ω^α.
  first : ⊢[ α , β ⊕ 𝟙 ] s → ⊢[ ω^⟨ α ⟩ , β ] s
  first (rule r h hs ds) = rule r (λ i → ω^⟨ h i ⟩) (λ i → ω^-mono (hs i)) (λ i → first (ds i))
  first {α} {β} (cut {σ = σ} c σ< a₀ a₁ d₀ d₁) with σ <? β
  ... | yes σ<β = cut c σ<β (ω^-mono a₀) (ω^-mono a₁) (first d₀) (first d₁)
  ... | no σ≮β =
    weaken (<⇒≤ (ω^-closed {γ = α} (ω^-mono a₀) (ω^-mono a₁))) (<⊕𝟙-≤ σ<)
           (reduce c (weaken ≤-refl β≤σ (first d₀)) (weaken ≤-refl β≤σ (first d₁)))
    where
      β≤σ = not<-≤ σ≮β

  -- A cut of rank σ < β + ω^ρ, once its premises are treated.
  private
    cut-case : ∀ {σ α₀ α₁ s₀ s₁} → 𝟘 < ρ → Cut σ s₀ s₁ s → σ < β ⊕ ω^⟨ ρ ⟩ →
               α₀ < α → α₁ < α → ⊢[ φ ρ α₀ , β ] s₀ → ⊢[ φ ρ α₁ , β ] s₁ →
               (∀ {γ ρs} → All (_< ρ) ρs → ⊢[ γ , β ⊕ Σω ρs ] s → ⊢[ apply ρs γ , β ] s) →
               ⊢[ φ ρ α , β ] s
    cut-case {ρ = ρ} {β = β} {α = α} {σ = σ} {α₀ = α₀} {α₁ = α₁} p c σ< a₀ a₁ e₀ e₁ peel′
      with σ <? β
    ... | yes σ<β = cut c σ<β (φ-mono₂ {α = ρ} a₀) (φ-mono₂ {α = ρ} a₁) e₀ e₁
    ... | no σ≮β
      with ranks (≤-trans (not<-≤ σ≮β) (<⇒≤ (<⊕𝟙 σ))) (rank-of-cut p (not<-≤ σ≮β) σ<)
    ... | ρs , below , e =
      weaken (<⇒≤ (throughs {α = α} below height)) ≤-refl
             (peel′ below (weaken ≤-refl (≈⇒≤ e) again))
      where
        β≤σ+1 = ≤-trans (not<-≤ σ≮β) (<⇒≤ (<⊕𝟙 σ))
        h₀ = φ ρ α₀
        h₁ = φ ρ α₁
        h = (h₀ ⊕ h₁) ⊕ 𝟙
        height : h < φ ρ α
        height = height-of-cut {α = α} p (φ-mono₂ {α = ρ} a₀) (φ-mono₂ {α = ρ} a₁)
        again : ⊢[ h , σ ⊕ 𝟙 ] _
        again = cut c (<⊕𝟙 σ) (≤-< (≤⊕ h₀ h₁) (<⊕𝟙 (h₀ ⊕ h₁))) (≤-< (⊕≤ h₀ h₁) (<⊕𝟙 (h₀ ⊕ h₁)))
                    (weaken ≤-refl β≤σ+1 e₀) (weaken ≤-refl β≤σ+1 e₁)

  elim′ : Acc _<_ ρ → ⊢[ α , β ⊕ ω^⟨ ρ ⟩ ] s → ⊢[ φ ρ α , β ] s
  elim″ : 𝟘 < ρ → Acc _<_ ρ → ⊢[ α , β ⊕ ω^⟨ ρ ⟩ ] s → ⊢[ φ ρ α , β ] s
  peel : (∀ {ρ′} → ρ′ < ρ → Acc _<_ ρ′) → All (_< ρ) ρs →
         ⊢[ γ , β ⊕ Σω ρs ] s → ⊢[ apply ρs γ , β ] s

  elim′ {ρ} {α} {β} a d with trichotomous 𝟘 ρ
  ... | tri< 𝟘<ρ _ _ = elim″ 𝟘<ρ a d
  ... | tri≈ _ e _ =
    weaken (≈⇒≤ (cong (λ t → φᵛ t (term α)) e)) ≤-refl
           (first (weaken ≤-refl (≈⇒≤ (cong (λ t → term β ⊕ᵛ φᵛ 𝟎 t) (sym e))) d))
  ... | tri> _ _ (lt ())

  elim″ p a (rule r h hs ds) =
    rule r (λ i → φ _ (h i)) (λ i → height-of-premise (hs i)) (λ i → elim″ p a (ds i))
  elim″ p a@(acc rec) (cut c σ< a₀ a₁ d₀ d₁) =
    cut-case p c σ< a₀ a₁ (elim″ p a d₀) (elim″ p a d₁) (peel rec)

  peel {β = β} rec [] d = weaken ≤-refl (≈⇒≤ (⊕-𝟎 (term β))) d
  peel {β = β} rec (_∷_ {x = ρ₁} {xs = ρs} q qs) d =
    elim′ (rec q) (peel {β = β ⊕ ω^⟨ ρ₁ ⟩} rec qs
                         (weaken ≤-refl (≈⇒≤ (sym (⊕-assoc β ω^⟨ ρ₁ ⟩ (Σω ρs)))) d))

  -- Predicative cut elimination.
  elim : ∀ ρ → ⊢[ α , β ⊕ ω^⟨ ρ ⟩ ] s → ⊢[ φ ρ α , β ] s
  elim ρ = elim′ (wf ρ)
