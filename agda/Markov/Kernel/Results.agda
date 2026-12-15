{-# OPTIONS --safe #-}

module Markov.Kernel.Results where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Integer using (ℤ)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
import Data.Unit
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Relation.Nullary using (¬_)

open import Conditional.Continuity.Continuity as Continuity using (Baire; module Sequences; Markov)
open import Base.Consistency.Consistency as Consistency using (Valid)
open import Shared.Evaluation.Decision as Decision using (evaluates?)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; app; quote′; var-here; var-there)
open import Shared.Kernel.Definition as Definition using (below)
import Markov.Interpretation.Cover as C
import Markov.Interpretation.Semantics as Semantics
import Markov.Interpretation.Types as Local
open import Markov.Kernel.Principle
open import Markov.Kernel.Discharge using (conditional-proof; valid-given-axiom)
open import Markov.Interpretation.Soundness using (sound)
open import Markov.Interpretation.Consistency using (with-markov)
open import Shared.Semantics.Model as Model using (Memberᴹ; ⟦_⟧; ⟦_⟧ᵗ; Env; _▹_)
import Shared.Kernel.Bundle as Bundle
open import Shared.Kernel.Rules as Rules using (_⊢_; impE; assume; markovNil; withMP)
open import Shared.Kernel.Step as Step using (check; check-derives; checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax as Syntax
import Shared.Semantics.Types as Types
open Types using (_·_⇓_; pi; both)

private
  module M (R : Set) = Semantics Types.noSeed R
  module T (R : Set) = Local Types.noSeed R

  variable
    n : ℕ
    p q : Fm n
    m goal : Fm 0

data Positive : Fm n → Set where
  eq : ∀ {s t} → Positive {n} (Equal s t)
  eval : ∀ {k r c v} → Positive {n} (Eval k r c v)
  nat : ∀ {l a b} → Positive {n} (EqMember l TNat a b)
  bot : Positive {n} Bot
  both : Positive p → Positive q → Positive (And p q)
  either : Positive p → Positive q → Positive (Or p q)
  some : ∀ {p} → Positive p → Positive {n} (Ex p)

data Goal : Fm n → Set where
  result : Positive p → Goal p
  given : Positive p → Goal q → Goal (Imp p q)
  each : ∀ {p} → Goal p → Goal {n} (All p)
  sequence : ∀ {l s t} → Goal {n} (EqMember l Baire s t)
  on-sequences : ∀ {l s t} → Goal q → Goal (Imp (EqMember l Baire s t) q)

private
  module B (l : ℤ) where
    module L = Types.OfLevel (below l)

    baire : L.Ty Baire Baire
    baire = L.binder pi L.nat λ _ _ _ →
      both (numeral 1 , app quote′ quote′ (var-there var-here))
           (numeral 1 , app quote′ quote′ (var-there var-here)) L.nat

    module At (R : Set) where
      module K = T.OfLevel R (below l)
      open C R

      local : K.Ty Baire Baire
      local = K.binder pi K.nat λ _ _ _ → pure
        (both (numeral 1 , app quote′ quote′ (var-there var-here))
              (numeral 1 , app quote′ quote′ (var-there var-here)) K.nat)

      into : ∀ {f g} → Memberᴹ l Baire f g → M.Memberᴹ R l Baire f g
      into (p , h) = local , λ x y e →
        let u , v , a , b , z = L.uv p baire h x y e
         in pure (u , v , a , b , λ _ → pure z)

    from : ∀ {f g} → (∀ R → C.J R (M.Memberᴹ R l Baire f g)) → Memberᴹ l Baire f g
    from {f} {g} d = baire , go
      where
        go : L.El baire f g
        go x y e = C.run R (d R) λ { (p , h) →
          C.run R (K.uv p local h x y e) λ { (u , v , a , b , z) →
            C.run R (z Data.Unit.tt) λ m → u , v , a , b , m } }
          where
            R = Σ[ u ∈ Tree ] Σ[ v ∈ Tree ] (f · x ⇓ u) × (g · y ⇓ v) × Types.Natural u v
            open At R

  module _ (R : Set) where
    open M R using () renaming (⟦_⟧ to ⟪_⟫)

    same : ∀ (s : Tm n) η → M.⟦_⟧ᵗ R s η ≡ ⟦ s ⟧ᵗ η
    same (atom _) η = refl
    same (s ∙ t) η = cong₂ _∙_ (same s η) (same t η)
    same (var _) η = refl

    env : ∀ (η : Env n) v → ∀ x → M._▹_ R η v x ≡ (η ▹ v) x
    env η v (bound zero) = refl
    env η v (bound (suc _)) = refl
    env η v (free _) = refl

    read : Positive p → ∀ η → ⟪ p ⟫ η → ⟦ p ⟧ η
    read (eq {_} {s} {t}) η h rewrite same s η | same t η = h
    read (eval {_} {k} {r} {c} {v}) η h rewrite same k η | same r η | same c η | same v η = h
    read (nat {_} {l} {a} {b}) η (t , e) rewrite same a η | same b η = L.nat , K.uv t K.nat e
      where
        module L = Types.OfLevel (below l)
        module K = T.OfLevel R (below l)
    read bot η ()
    read (both a b) η (x , y) = read a η x , read b η y
    read (either a b) η (inj₁ x) = inj₁ (read a η x)
    read (either a b) η (inj₂ y) = inj₂ (read b η y)
    read (some {p = b} a) η (v , x) = v , read a (η ▹ v) (proj₁ (M.ext R b (env η v)) x)

    give : Positive p → ∀ η → ⟦ p ⟧ η → ⟪ p ⟫ η
    give (eq {_} {s} {t}) η h rewrite same s η | same t η = h
    give (eval {_} {k} {r} {c} {v}) η h rewrite same k η | same r η | same c η | same v η = h
    give (nat {_} {l} {a} {b}) η (t , e) rewrite same a η | same b η = K.nat , L.uv t L.nat e
      where
        module L = Types.OfLevel (below l)
        module K = T.OfLevel R (below l)
    give bot η ()
    give (both a b) η (x , y) = give a η x , give b η y
    give (either a b) η (inj₁ x) = inj₁ (give a η x)
    give (either a b) η (inj₂ y) = inj₂ (give b η y)
    give (some {p = b} a) η (v , x) = v , proj₂ (M.ext R b (env η v)) (give a (η ▹ v) x)

    give-seq : ∀ l (s t : Tm n) η → ⟦ EqMember l Baire s t ⟧ η → ⟪ EqMember l Baire s t ⟫ η
    give-seq l s t η h rewrite same s η | same t η = B.At.into l R h

    local-seq : ∀ l (s t : Tm n) η → ⟪ EqMember l Baire s t ⟫ η →
      M.Memberᴹ R l Baire (⟦ s ⟧ᵗ η) (⟦ t ⟧ᵗ η)
    local-seq l s t η h rewrite same s η | same t η = h

extract : Goal p → ∀ η → (∀ R → C.J R (M.⟦_⟧ R p η)) → ⟦ p ⟧ η
extract {p = p} (result a) η d = C.run _ (d (⟦ p ⟧ η)) (read _ a η)
extract (given a b) η d x = extract b η λ R → C._>>=_ R (d R) λ f → f (give R a η x)
extract (each {p = b} a) η d v = extract a (η ▹ v) λ R →
  C._>>=_ R (d R) λ f → C.mapJ R (proj₁ (M.ext R b (env R η v))) (f v)
extract (sequence {_} {l} {s} {t}) η d = B.from l λ R → C.mapJ R (local-seq R l s t η) (d R)
extract (on-sequences {l = l} {s} {t} a) η d x =
  extract a η λ R → C._>>=_ R (d R) λ f → f (give-seq R l s t η x)

positive-sound : Principle m → Goal goal → (m ∷ []) ⊢ goal → ∀ η → ⟦ goal ⟧ η
positive-sound ax shape d η = extract shape η λ R → with-markov Types.noSeed R ax d η []

conditional : Principle m → Goal goal → [] ⊢ Imp m goal → ∀ η → ⟦ goal ⟧ η
conditional {m} ax shape d = positive-sound ax shape (impE d (assume m))

positive-checked : Principle m → Goal goal → ∀ π → check π ≡ just ((m ∷ []) ⊦ goal) → ∀ η → ⟦ goal ⟧ η
positive-checked ax shape π ok = positive-sound ax shape (check-derives π ok)

total : ∀ {l} {f : Tm 0} → Principle m → (m ∷ []) ⊢ EqMember l Baire f f →
  ∀ η i → Σ[ v ∈ ℕ ] (⟦ f ⟧ᵗ η) · numeral i ⇓ numeral v
total {l = l} ax d η = Sequences.total l (positive-sound ax sequence d η)

markov-rule : Positive goal → [] ⊢ Imp (Imp goal Bot) Bot → ∀ η → ⟦ goal ⟧ η
markov-rule {goal} shape d η = C.run R (sound Types.noSeed R d η []) λ h →
  C.run R (h λ a → C.abort R (read R shape η a)) ⊥-elim
  where R = ⟦ goal ⟧ η

consistent : Principle m → ¬ ((m ∷ []) ⊢ Bot)
consistent ax d = positive-sound ax (result bot) d (λ _ → Nil)

never-false : Principle m → ∀ π → check π ≡ just ((m ∷ []) ⊦ Bot) → ⊥
never-false ax π accepted = consistent ax (check-derives π accepted)

extract-checked : Goal goal → ∀ π → checkMarkov π ≡ just ([] ⊦ goal) → ∀ η → ⟦ goal ⟧ η
extract-checked shape π ok = conditional nil-result shape (conditional-proof π ok)

kernel-consistent : ∀ π → checkMarkov π ≡ just ([] ⊦ Bot) → ⊥
kernel-consistent π ok = extract-checked (result bot) π ok (λ _ → Nil)

bundle-consistent : ∀ d → Bundle.checkBundle withMP d ≡ just ([] ⊦ Bot) → ⊥
bundle-consistent d ok with Bundle.accepted withMP d ok
... | π , accepted = kernel-consistent π accepted

private
  ordinary : Markov → ∀ η → ⟦ markovNil ⟧ η
  ordinary mp η c possible with mp (λ i → Evalᵣ (numeral i) Nil c Nil)
    (λ i → evaluates? (numeral i) Nil c Nil)
    (λ no → possible λ { (k , e) → no (depth k , numeric-run e) })
  ... | i , run = numeral i , run

kernel-sound : Markov → ∀ π {g p} → checkMarkov π ≡ just (g ⊦ p) → Valid g p
kernel-sound mp π ok = valid-given-axiom (ordinary mp) (replay-derives π ok)
