{-# OPTIONS --safe #-}

module Markov.Ordinals.MarkovBounds where

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Level using (0ℓ)
open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; suc; _⊔_) renaming (_≤_ to _≤ⁿ_)
import Data.Nat.Properties as N
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; 𝟙; _⊕_; fin; fin-mono; ≤-<; ≤⊕; ⊕≤; <⊕𝟙)
open import Shared.Ordinals.Cantor as Cantor using (fin<ω; ω<ω²; <-trans)
open import Shared.ProofTheory.Closing as Closing using (Trees; close; nil)
open import Shared.ProofTheory.CutElimination as CutElimination using (cut-free; tower)
open import Shared.ProofTheory.Embedding as Embedding using (Embeds)
open import Base.Ordinals.Exact as Exact using (ν)
import Base.Levels.LevelDecided as LevelDecided
import Base.Levels.LevelExact as LevelExact
open import Markov.Kernel.Principle public
open import Base.Programs.ProgramOrder as ProgramOrder using (Program-order)
import Base.Programs.ProgramTrue as ProgramTrue
open import Shared.Kernel.Rules as Rules using (withMP; markovNil)
open import Shared.Kernel.Step as Step using (check; checkMarkov; _⊦_)
import Shared.Kernel.Syntax as S
open import Shared.ProofTheory.Tait as Tait
open import Shared.ProofTheory.Truth as Truth using (ruled-pair)
open import Base.Ordinals.UpperBound as UpperBound using (TI; _⟨_,_⟩; along-bounded; no-climb; no-falsity; Base; base; Agrees; Holds-in)
import Shared.Reflection.WithEvaluation as E

private
  variable
    T : Atoms
    Γ : Seq
    ρ : ℕ
    m p : S.Fm 0

  up : ∀ k → fin k < fin (suc k)
  up k = fin-mono (N.n<1+n k)

  -- Four inferences above the identity sequent.
  instance-dne : ∀ A → rank A ≤ⁿ 2 →
    T ⊢[ fin 8 ∣ ρ ] or (and (or (~ A) (ne nil nil)) (eq nil nil)) A ∷ Γ
  instance-dne A small =
    right (here refl) (up 7)
      (left (there (here refl)) (up 6)
        (both (here refl) (up 5)
          (left (here refl) (up 4)
            (excluded 2 A small (there (there (there (here refl)))) (here refl)))
          (up 5) (same (here refl))))

  markov : ∀ η → Principle m → T ⊢[ fin 10 ∣ ρ ] close η m ∷ Γ
  markov η nil-result =
    every (here refl) (λ _ → fin 8) (λ _ → fin-mono (N.m<n⇒m<1+n (N.n<1+n 8))) λ c →
      instance-dne _ (N.n≤1+n 1)
  markov η numeric =
    every (here refl) (λ _ → fin 9) (λ _ → up 9) λ c →
      every (here refl) (λ _ → fin 8) (λ _ → up 8) λ v →
        instance-dne _ N.≤-refl
  markov η raw =
    every (here refl) (λ _ → fin 9) (λ _ → up 9) λ c →
      every (here refl) (λ _ → fin 8) (λ _ → up 8) λ v →
        instance-dne _ (N.n≤1+n 1)

  rank-limit : ∀ η → Principle m → rank (close η m) ≤ⁿ 7
  rank-limit η nil-result = N.≤-trans (N.n≤1+n 5) (N.n≤1+n 6)
  rank-limit η numeric = N.≤-refl
  rank-limit η raw = N.n≤1+n 6

  leaf : Embeds T ([] ⊦ markovNil)
  leaf = fin 10 , <-trans (fin<ω 10) ω<ω² , 0 , λ η → markov η nil-result

module EvaluationMP = E.WithMarkov leaf

without-markov : Principle m → Embeds T ((m ∷ []) ⊦ p) →
  Σ[ α ∈ O ] (∀ η → T ⊢[ α ∣ 0 ] close η p ∷ [])
without-markov {m = m} ax (h , small , r , d) =
  tower (8 ⊔ r) ((fin 10 ⊕ h) ⊕ 𝟙) , λ η →
    cut-free (cut (close η m) (N.≤-trans (Data.Nat.s≤s (rank-limit η ax)) (N.m≤m⊔n 8 r))
      (≤-< (≤⊕ (fin 10) h) (<⊕𝟙 _)) (markov η ax)
      (≤-< (⊕≤ (fin 10) h) (<⊕𝟙 _)) (weaken swap (widen (N.m≤n⊔m 8 r) (d η))))

consistent-embedded : Principle m → Embeds T ((m ∷ []) ⊦ S.Bot) → ⊥
consistent-embedded ax d with without-markov ax d
... | α , proof = no-falsity (proof (λ _ → S.Nil))

bounded-embedded : ∀ Prec p₀ (ι : Base p₀) → Agrees T p₀ (base ι) →
  Principle m → Embeds T ((m ∷ []) ⊦ TI Prec p₀) →
  ∀ (η : Trees) (f : O → S.Tree) → ¬ (∀ {β γ} → β < γ → Holds-in (base ι) (close η (Prec ⟨ f β , f γ ⟩)))
bounded-embedded Prec p₀ ι fit ax d η f up with without-markov {p = TI Prec p₀} ax d
... | α , proof = no-climb η Prec p₀ ι α (along-bounded η Prec p₀ ι fit (proof η) (λ ())) f up

consistent-evaluation : Principle m → ∀ π → E.with-evaluation π ≡ true →
  check π ≡ just ((m ∷ []) ⊦ S.Bot) → ⊥
consistent-evaluation ax π used ok = consistent-embedded ax (E.embedding-with-evaluation π used ok)

limit-evaluation : Principle m → ∀ p₀ π → E.with-evaluation π ≡ true →
  ¬ (check π ≡ just ((m ∷ []) ⊦ TI Program-order p₀))
limit-evaluation ax p₀ π used ok =
  bounded-embedded Program-order p₀ (E.std p₀) (E.agreed p₀) ax (E.embedding-with-evaluation π used ok)
    η ν λ {β} {γ} lt →
      E.Std.true-is-held η (Program-order ⟨ ν β , ν γ ⟩)
        (ruled-pair E.proper Program-order refl (ν β) (ν γ)) (ProgramTrue.laid-whole _ lt)
  where
    η : Trees
    η _ = S.Nil

module Full (em : ExcludedMiddle 0ℓ) where
  module D = LevelDecided em
  module X = LevelExact em

  limit : Principle m → ∀ p₀ π → ¬ (check π ≡ just ((m ∷ []) ⊦ TI Program-order p₀))
  limit ax p₀ π ok =
    bounded-embedded Program-order p₀ (D.modelled p₀) (D.agreed p₀) ax (D.embedding-classical π ok)
      η ν λ {β} {γ} lt →
        D.held-if-true (Program-order ⟨ ν β , ν γ ⟩) (D.whole-subst (UpperBound.pair-at (ν β) (ν γ)) Program-order)
          (D.Std.agrees η) (X.laid-in-model _ lt)
    where
      η : Trees
      η _ = S.Nil

  kernel-limit : ∀ p₀ π → ¬ (checkMarkov π ≡ just ([] ⊦ TI Program-order p₀))
  kernel-limit p₀ π ok with D.Including.embed withMP (λ _ → leaf) π ok
  ... | h , _ , r , d =
    no-climb η Program-order p₀ (D.modelled p₀) (tower r h)
      (along-bounded η Program-order p₀ (D.modelled p₀) (D.agreed p₀) (cut-free (d η)) (λ ()))
      ν λ {β} {γ} lt →
        D.held-if-true (Program-order ⟨ ν β , ν γ ⟩) (D.whole-subst (UpperBound.pair-at (ν β) (ν γ)) Program-order)
          (D.Std.agrees η) (X.laid-in-model _ lt)
    where
      η : Trees
      η _ = S.Nil

kernel-limit-evaluation : ∀ p₀ π → EvaluationMP.uses π ≡ true →
  ¬ (checkMarkov π ≡ just ([] ⊦ TI Program-order p₀))
kernel-limit-evaluation p₀ π used ok with EvaluationMP.checked π used ok
... | h , _ , r , d =
  no-climb η Program-order p₀ (E.std p₀) (tower r h)
    (along-bounded η Program-order p₀ (E.std p₀) (E.agreed p₀) (cut-free (d η)) (λ ()))
    ν λ {β} {γ} lt →
      E.Std.true-is-held η (Program-order ⟨ ν β , ν γ ⟩)
        (ruled-pair E.proper Program-order refl (ν β) (ν γ)) (ProgramTrue.laid-whole _ lt)
  where
    η : Trees
    η _ = S.Nil
