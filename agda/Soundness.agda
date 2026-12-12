{-# OPTIONS --safe #-}

open import Data.Nat using (ℕ; zero; suc)

open import Syntax

-- Whatever is derived holds: if the three predicates are fixed points of
-- their clauses, and what the evaluator returns is an evaluation.
module Soundness
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℕ → Tree → Tree → Set)
  (Memberᴹ : ℕ → Tree → Tree → Tree → Set)
  where

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)
  renaming (subst to transport)
open import Relation.Nullary using (yes; no)

open import Definition
open import Equality
open import Evaluator
open import Names
open import Rules
open import Semantics Evalᴹ Typeᴹ Memberᴹ

-- A sequent holds when its conclusion does wherever its hypotheses do.
Valid : Hyps → Fm 0 → Set
Valid g p = ∀ η → Every (λ h → ⟦ h ⟧ η) g → ⟦ p ⟧ η

private
  -- A hypothesis that was discharged, back among the others.
  restore : ∀ {η} p {g} → ⟦ p ⟧ η → Every (λ h → ⟦ h ⟧ η) (delete p g) → Every (λ h → ⟦ h ⟧ η) g
  restore p {[]} x [] = []
  restore p {h ∷ g} x hs with h ≟ᶠ p
  restore p {h ∷ g} x hs | yes refl = x ∷ restore p x hs
  restore p {h ∷ g} x (y ∷ hs) | no _ = y ∷ restore p x hs

  -- Hypotheses that do not mention a name hold whatever it is.
  refresh :
    ∀ {x g} (η : Env 0) v
    → Every (Fresh x) g
    → Every (λ h → ⟦ h ⟧ η) g
    → Every (λ h → ⟦ h ⟧ (η [ x ↦ v ])) g
  refresh η v [] [] = []
  refresh η v (_∷_ {x = h} fr frs) (y ∷ ys) = proj₂ (fresh-update h fr η v) y ∷ refresh η v frs ys

  embed-sem : ∀ {n} (t : Tree) (η : Env n) → ⟦ embed t ⟧ᵗ η ≡ t
  embed-sem (atom s) η = refl
  embed-sem (l ∙ r) η rewrite embed-sem l η | embed-sem r η = refl

  pairˡ : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → l ≡ l′
  pairˡ refl = refl

  pairʳ : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → r ≡ r′
  pairʳ refl = refl

  atomic : ∀ {s t} → Tree.atom s ≡ atom t → s ≡ t
  atomic refl = refl

  -- The motive at a term, under the two binders of the case for pairs.
  of-sem :
    ∀ (t : Tm 2) (motive : Fm 1) (η : Env 0) l r
    → ⟦ instantiateWith t motive ⟧ (η ▹ l ▹ r) ↔ ⟦ motive ⟧ (η ▹ ⟦ t ⟧ᵗ (η ▹ l ▹ r))
  of-sem t motive η l r =
    (λ x → proj₁ (ext motive same) (proj₁ (instantiate-sem t motive (η ▹ l ▹ r)) x))
      , (λ x → proj₂ (instantiate-sem t motive (η ▹ l ▹ r)) (proj₂ (ext motive same) x))
    where
      same : ∀ x → (frees (η ▹ l ▹ r) ▹ ⟦ t ⟧ᵗ (η ▹ l ▹ r)) x ≡ (η ▹ ⟦ t ⟧ᵗ (η ▹ l ▹ r)) x
      same (bound zero) = refl
      same (free x) = refl

module _
  (unfolds : ∀ p args → length args ≡ arity p → ∀ η → ⟦ unfold p args ⟧ η ↔ ⟦ Atomic p args ⟧ η)
  (runs : ∀ budget env code {v depth} → eval budget env code ≡ just (v , depth) → Evalᴹ (numeral depth) env code v)
  where

  soundness : ∀ {g p} → g ⊢ p → Valid g p
  soundness (assume p) η (h ∷ []) = h
  soundness (impI p d) η hs x = soundness d η (restore p x hs)
  soundness (impE {g = g} d e) η hs = soundness d η (++⁻ˡ g hs) (soundness e η (++⁻ʳ g hs))
  soundness (andI {g = g} d e) η hs = soundness d η (++⁻ˡ g hs) , soundness e η (++⁻ʳ g hs)
  soundness (andE1 d) η hs = proj₁ (soundness d η hs)
  soundness (andE2 d) η hs = proj₂ (soundness d η hs)
  soundness (orI1 d q) η hs = inj₁ (soundness d η hs)
  soundness (orI2 p d) η hs = inj₂ (soundness d η hs)
  soundness (orE {g = g} {p = p} {q = q} {d₁ = d₁} d e₁ e₂) η hs with soundness d η (++⁻ˡ g hs)
  ... | inj₁ x = soundness e₁ η (restore p x (++⁻ˡ (delete p d₁) (++⁻ʳ g hs)))
  ... | inj₂ y = soundness e₂ η (restore q y (++⁻ʳ (delete p d₁) (++⁻ʳ g hs)))
  soundness (botE p d) η hs = ⊥-elim (soundness d η hs)
  soundness (allI {p = p} x fresh d) η hs v =
    proj₂ (abstract-sem x p η v) (soundness d (η [ x ↦ v ]) (refresh η v fresh hs))
  soundness (allE t {q} d) η hs = proj₂ (instantiate₀-sem t q η) (soundness d η hs (⟦ t ⟧ᵗ η))
  soundness (exI q t d) η hs = ⟦ t ⟧ᵗ η , proj₁ (instantiate₀-sem t q η) (soundness d η hs)
  soundness (exE {g = g} {d = ds} {r = r} x {q} d e freshQ freshR freshRest) η hs
    with soundness d η (++⁻ˡ g hs)
  ... | v , body = proj₁ (fresh-update r freshR η v) (soundness e η′ (restore witness here rest))
    where
      η′ : Env 0
      η′ = η [ x ↦ v ]

      witness : Fm 0
      witness = instantiate (var (free x)) q

      rest : Every (λ h → ⟦ h ⟧ η′) (delete witness ds)
      rest = refresh η v freshRest (++⁻ʳ g hs)

      -- The body at the name, where the name is what the body is at.
      atName : ⟦ q ⟧ (η′ ▹ η′ (free x))
      atName =
        transport
          (λ z → ⟦ q ⟧ (η′ ▹ z))
          (sym (update-same η x v))
          (fresh→ q freshQ (λ { zero → refl }) (λ y ne → sym (update-other η x v y ne)) body)

      here : ⟦ witness ⟧ η′
      here = proj₂ (instantiate₀-sem (var (free x)) q η′) atName
  soundness (refl′ t) η hs = refl
  soundness (subst′ {g = g} {s = s} {t = t} motive d e) η hs =
    proj₂
      (instantiate₀-sem t motive η)
      ( transport
          (λ z → ⟦ motive ⟧ (η ▹ z))
          (soundness d η (++⁻ˡ g hs))
          (proj₁ (instantiate₀-sem s motive η) (soundness e η (++⁻ʳ g hs)))
      )
  soundness (pairInj1 d) η hs = pairˡ (soundness d η hs)
  soundness (pairInj2 d) η hs = pairʳ (soundness d η hs)
  soundness (clash d (atoms ne)) η hs = ne (atomic (soundness d η hs))
  soundness (clash d atomPair) η hs with soundness d η hs
  ... | ()
  soundness (clash d pairAtom) η hs with soundness d η hs
  ... | ()
  soundness (eqDec s t) η hs with ⟦ s ⟧ᵗ η ≟ᵗʳᵉᵉ ⟦ t ⟧ᵗ η
  ... | yes eq = inj₁ eq
  ... | no ne = inj₂ ne
  soundness (induct {g = g} motive d e) η hs = everywhere
    where
      forAtoms : ∀ v → ⟦ notPair ⟧ (η ▹ v) → ⟦ motive ⟧ (η ▹ v)
      forAtoms = soundness d η (++⁻ˡ g hs)

      forBoth : ⟦ forPairs motive ⟧ η
      forBoth = soundness e η (++⁻ʳ g hs)

      everywhere : ∀ v → ⟦ motive ⟧ (η ▹ v)
      everywhere (atom s) = forAtoms (atom s) (λ x y ())
      everywhere (l ∙ r) =
        proj₁
          (of-sem (var (bound 1F) ∙ var (bound 0F)) motive η l r)
          ( forBoth
              l
              r
              (proj₂ (of-sem (var (bound 1F)) motive η l r) (everywhere l))
              (proj₂ (of-sem (var (bound 0F)) motive η l r) (everywhere r))
          )
  soundness (fold p args len d) η hs = proj₁ (unfolds p args len η) (soundness d η hs)
  soundness (unfold′ {predicate = p} {args = args} d len) η hs =
    proj₂ (unfolds p args len η) (soundness d η hs)
  soundness (evalRun budget env code {v} {depth} eq) η hs
    rewrite embed-sem (numeral depth) η | embed-sem env η | embed-sem code η | embed-sem v η =
    runs budget env code eq

  -- Nothing is derived from no hypotheses that does not hold; so not
  -- what is false.
  consistency : [] ⊢ Bot → Data.Empty.⊥
  consistency d = soundness d (λ { (free x) → Nil }) []
