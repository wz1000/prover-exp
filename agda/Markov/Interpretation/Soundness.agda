{-# OPTIONS --safe #-}

open import Shared.Semantics.Types using (Seed)

module Markov.Interpretation.Soundness (S : Seed) (Answer : Set) where

open import Shared.Kernel.Syntax as Syntax
open import Markov.Interpretation.Cover Answer
open import Markov.Interpretation.Semantics S Answer
open import Shared.Evaluation.Evaluation as Evaluation using (eval-sound)
import Markov.Interpretation.Evaluates
import Markov.Interpretation.Typing

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using ([]; _∷_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym)
  renaming (subst to transport)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Definition as Definition
open import Shared.Kernel.Equality as Equality
open import Shared.Kernel.Names as Names
open import Shared.Kernel.Rules as Rules

private
  both : ∀ {A B : Set} → (A → B) × (B → J A) → (A → J B) × (B → J A)
  both (f , g) = (λ a → pure (f a)) , g

  unfolds : ∀ p args → length args ≡ arity p → ∀ η →
    (⟦ unfold p args ⟧ η → J (⟦ Atomic p args ⟧ η)) × (⟦ Atomic p args ⟧ η → J (⟦ unfold p args ⟧ η))
  unfolds Evaluates args len η = Markov.Interpretation.Evaluates.unfolds S Answer args len η
  unfolds (SameType l) args len η = both (Markov.Interpretation.Typing.unfolds-type S Answer l η args len)
  unfolds (SameMember l) args len η = both (Markov.Interpretation.Typing.unfolds-member S Answer l η args len)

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

  everywhere : (motive : Fm 1) (η : Env 0) → ⟦ All (Imp notPair motive) ⟧ η →
    ⟦ forPairs motive ⟧ η → ⟦ All motive ⟧ η
  everywhere p η base step (atom s) =
    base (atom s) >>= λ prove → prove (λ _ → pure λ _ → pure λ ())
  everywhere p η base step (l ∙ r) =
    step l >>= λ onL → onL r >>= λ onLR →
    everywhere p η base step l >>= λ left →
    everywhere p η base step r >>= λ right →
    onLR (proj₂ (of-sem (var (bound 1F)) p η l r) left) >>= λ next →
    mapJ (proj₁ (of-sem (var (bound 1F) ∙ var (bound 0F)) p η l r))
         (next (proj₂ (of-sem (var (bound 0F)) p η l r) right))

sound : ∀ {g p} → g ⊢ p → ∀ η → Every (λ h → ⟦ h ⟧ η) g → J (⟦ p ⟧ η)
sound (assume p) η (x ∷ []) = pure x
sound (impI p d) η hs = pure λ x → sound d η (restore p x hs)
sound (impE {g = g} d e) η hs = sound d η (++⁻ˡ g hs) >>= λ f → sound e η (++⁻ʳ g hs) >>= f
sound (andI {g = g} d e) η hs = sound d η (++⁻ˡ g hs) >>= λ x → mapJ (x ,_) (sound e η (++⁻ʳ g hs))
sound (andE1 d) η hs = mapJ proj₁ (sound d η hs)
sound (andE2 d) η hs = mapJ proj₂ (sound d η hs)
sound (orI1 d q) η hs = mapJ inj₁ (sound d η hs)
sound (orI2 p d) η hs = mapJ inj₂ (sound d η hs)
sound (orE {g = g} {p = p} {q = q} {d₁ = d₁} d e₁ e₂) η hs =
  sound d η (++⁻ˡ g hs) >>= λ
    { (inj₁ x) → sound e₁ η (restore p x (++⁻ˡ (delete p d₁) (++⁻ʳ g hs)))
    ; (inj₂ y) → sound e₂ η (restore q y (++⁻ʳ (delete p d₁) (++⁻ʳ g hs))) }
sound (botE p d) η hs = mapJ ⊥-elim (sound d η hs)
sound (allI {p = p} x fresh d) η hs = pure λ v →
  mapJ (proj₂ (abstract-sem x p η v)) (sound d (η [ x ↦ v ]) (refresh η v fresh hs))
sound (allE t {q} d) η hs =
  sound d η hs >>= λ f → mapJ (proj₂ (instantiate₀-sem t q η)) (f (⟦ t ⟧ᵗ η))
sound (exI q t d) η hs = mapJ (λ x → ⟦ t ⟧ᵗ η , proj₁ (instantiate₀-sem t q η) x) (sound d η hs)
sound (exE {g = g} {d = ds} {r = r} x {q} d e freshQ freshR freshRest) η hs =
  sound d η (++⁻ˡ g hs) >>= go
  where
    go : ⟦ Ex q ⟧ η → J (⟦ r ⟧ η)
    go (v , body) = mapJ (proj₁ (fresh-update r freshR η v)) (sound e η′ (restore witness here rest))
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
sound (refl′ t) η hs = pure refl
sound (subst′ {g = g} {s = s} {t = t} motive d e) η hs =
  sound d η (++⁻ˡ g hs) >>= λ eq → sound e η (++⁻ʳ g hs) >>= λ atS →
    pure (proj₂ (instantiate₀-sem t motive η)
      (transport (λ z → ⟦ motive ⟧ (η ▹ z)) eq (proj₁ (instantiate₀-sem s motive η) atS)))
sound (pairInj1 d) η hs = mapJ pairˡ (sound d η hs)
sound (pairInj2 d) η hs = mapJ pairʳ (sound d η hs)
sound (clash d (atoms ne)) η hs = mapJ (λ eq → ne (atomic eq)) (sound d η hs)
sound (clash d atomPair) η hs = mapJ (λ ()) (sound d η hs)
sound (clash d pairAtom) η hs = mapJ (λ ()) (sound d η hs)
sound (eqDec s t) η hs with ⟦ s ⟧ᵗ η ≟ᵗʳᵉᵉ ⟦ t ⟧ᵗ η
... | yes eq = pure (inj₁ eq)
... | no ne = pure (inj₂ λ eq → pure (ne eq))
sound (induct {g = g} motive d e) η hs =
  sound d η (++⁻ˡ g hs) >>= λ base → mapJ (everywhere motive η base) (sound e η (++⁻ʳ g hs))
sound (fold p args len d) η hs = sound d η hs >>= proj₁ (unfolds p args len η)
sound (unfold′ {predicate = p} {args = args} d len) η hs =
  sound d η hs >>= proj₂ (unfolds p args len η)
sound (evalRun budget env code {v} {depth} eq) η hs
  rewrite embed-sem (numeral depth) η | embed-sem env η | embed-sem code η | embed-sem v η =
  pure (eval-sound budget env code eq)
