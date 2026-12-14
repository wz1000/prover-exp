{-# OPTIONS --safe #-}

-- The proofs of level 0 prove no falsity, and induction along no order
-- as long as φ(ε₀, 0), by cut elimination and the stages, given the
-- raising hypothesis.
--
-- A proof of the fragment of `LevelEmbedding` is a derivation with no
-- cut beside the negated closure axioms; read at stages from 0
-- (`LevelTranslation`), it is a derivation of the calculus with stages for
-- the kernel, with no closure axiom left, below ω^ω^τ and with cuts below
-- ω^τ, for τ = ω^α and α below ε₀ its height; and in that calculus, with
-- its cuts eliminated, falsity has no derivation and transfinite induction
-- for an atom of one argument bounds its order by φ(τ, ω^ω^τ)
-- (`LevelBounded`). Nothing here uses excluded middle or a model of the
-- type predicates.
module Base.Levels.LevelConsistent where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥)
open import Data.Integer using (+_; -[1+_])
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing; is-nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Shared.ProofTheory.Closing as Closing using (Trees; form; ↑; ⟪_⟫; close; terms)
open import Base.Levels.LevelEmbedding as LevelEmbedding using (level-zero; cut-free-level-zero; outside)
import Base.Levels.LevelBounded as LevelBounded
open import Base.Levels.LevelFormulas as LevelFormulas
import Base.Levels.LevelKernel as LevelKernel
import Base.Levels.LevelNumerals as LevelNumerals
import Base.Levels.LevelRaising as LevelRaising
import Base.Levels.LevelTranslation as LevelTranslation
open import Shared.Kernel.Step as Step using (Proof; check; _⊦_)
import Shared.Kernel.Syntax as S
open S using (Tree; Fm; Pred)
import Shared.ProofTheory.Tait as T
open import Base.Ordinals.UpperBound as UpperBound using (TI)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; ≤-<; <-trans)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; φ; ε₀; <φ; ω^⟨_⟩)
import Shared.ProofTheory.CutElimination as CutElimination
import Data.Fin

-- The raising hypothesis for the clauses that ask for the members of a
-- domain other than Nat and Tree, at every choice of trees for the names;
-- for the others it is derived (`LevelRaising`).
Raises : Set
Raises = ∀ η → LevelRaising.RaisingHard η

private
  η₀ : Trees
  η₀ _ = S.atom "Nil"

  module B η = LevelBounded
    (LevelKernel.Fact η) (LevelKernel.Fiction η) (LevelKernel.never-both η) (LevelKernel.Complex η)
    (LevelKernel.complex? η) (LevelKernel.not-fact η) (LevelKernel.not-fiction η) (LevelKernel.clause η)

  module Tr η (raises : Raises) = LevelTranslation η (LevelRaising.raising η (raises η))

-- No falsity.

consistent-level-zero : Raises → ∀ π → level-zero π ≡ true → check π ≡ just ([] ⊦ S.Bot) → ⊥
consistent-level-zero raises π used accepted with cut-free-level-zero π used accepted
... | h , _ , ρ , d = B.consistent η₀ (Tr.τ η₀ raises (CutElimination.tower ρ h) 𝟘) (Tr.translate η₀ raises (d η₀) split 𝟘)
  where
    split : Tr.Split η₀ raises _ _
    split (here e) = inj₁ (here e)
    split (there (here refl)) = inj₂ (Tr.closure-axf η₀ raises (here refl))
    split (there (there (here refl))) = inj₂ (Tr.closure-axf η₀ raises (there (here refl)))
    split (there (there (there (here refl)))) = inj₂ (Tr.closure-axf η₀ raises (there (there (here refl))))
    split (there (there (there (there (here refl))))) =
      inj₂ (Tr.closure-axf η₀ raises (there (there (there (here refl)))))

-- A tree proved to be a type is one at a stage below ε₀.

private
  embedded : ∀ {n} (κ : Closing.Val 0 n) (d : Tree) → Closing.termᵗ κ (S.embed d) ≡ T.lift d
  embedded κ (S.atom s) = refl
  embedded κ (l S.∙ r) = cong₂ T._∙_ (embedded κ l) (embedded κ r)

types-below-ε₀ :
  Raises → ∀ π (d d′ : Tree) → level-zero π ≡ true
  → check π ≡ just ([] ⊦ S.Atomic (S.SameType (+ zero)) (S.embed d ∷ S.embed d′ ∷ []))
  → ∀ η → Σ[ γ ∈ O ] γ < ε₀ × Σ[ α ∈ O ] α < ε₀ × Σ[ ρ ∈ O ] ρ < ε₀
    × LevelKernel.⊢[_,_]_ η α ω^⟨ ρ ⟩ (pos (stage type γ) (T.lift d ∷ T.lift d′ ∷ []) ∷ [])
types-below-ε₀ raises π d d′ used accepted η with cut-free-level-zero π used accepted
... | h , _ , ρ , der =
  τ , Tr.τ-below-ε₀ η raises a , Tr.Hgt η raises τ , Tr.Hgt-below-ε₀ η raises (Tr.τ-below-ε₀ η raises a) ,
  τ , Tr.τ-below-ε₀ η raises a ,
  subst (λ ts → LevelKernel.⊢[_,_]_ η (Tr.Hgt η raises τ) ω^⟨ τ ⟩ (pos (stage type τ) ts ∷ []))
    (cong₂ (λ u v → u ∷ v ∷ []) (embedded ⟪ η ⟫ d) (embedded ⟪ η ⟫ d′))
    (Tr.translate η raises (der η) split 𝟘)
  where
    a = CutElimination.tower ρ h
    τ = Tr.τ η raises a 𝟘

    split : Tr.Split η raises _ _
    split (here e) = inj₁ (here e)
    split (there (here refl)) = inj₂ (Tr.closure-axf η raises (here refl))
    split (there (there (here refl))) = inj₂ (Tr.closure-axf η raises (there (here refl)))
    split (there (there (there (here refl)))) = inj₂ (Tr.closure-axf η raises (there (there (here refl))))
    split (there (there (there (there (here refl))))) =
      inj₂ (Tr.closure-axf η raises (there (there (there (here refl)))))

-- The atoms decided, read as they are: a base for the boundedness theorem.

private
  one-open : ∀ p → outside p 1 ≡ false
  one-open S.Evaluates = refl
  one-open (S.SameType (+ zero)) = refl
  one-open (S.SameType (+ suc _)) = refl
  one-open (S.SameType -[1+ _ ]) = refl
  one-open (S.SameMember (+ zero)) = refl
  one-open (S.SameMember (+ suc _)) = refl
  one-open (S.SameMember -[1+ _ ]) = refl

  shut : ∀ {p} → outside p 1 ≡ true → ⊥
  shut {p} o with trans (sym o) (one-open p)
  ... | ()

told-base : ∀ η p₀ → B.Base η p₀
told-base η p₀ = record
  { known = LevelNumerals.told η
  ; exclusive = λ fi fa → LevelKernel.never-both η fa fi
  ; silent⁺ = λ (o , _) → shut {p₀} o
  ; silent⁻ = λ (o , _) → shut {p₀} o
  ; opaque⁺ = LevelKernel.not-fiction η
  ; opaque⁻ = LevelKernel.not-fact η
  ; facts = λ fi fa → LevelKernel.never-both η fa fi
  ; fictions = λ fa fi → LevelKernel.never-both η fa fi
  ; open⁺ = λ (o , _) → shut {p₀} o
  ; open⁻ = λ (o , _) → shut {p₀} o
  }

-- A formula with no atom of a type predicate of level 0 is read the same
-- at every stage.

level-free : ∀ {n} → Fm n → Bool
level-free (S.Atomic p ts) = is-nothing (typed p (length ts))
level-free (S.And p q) = level-free p ∧ level-free q
level-free (S.Or p q) = level-free p ∧ level-free q
level-free (S.Imp p q) = level-free p ∧ level-free q
level-free (S.All p) = level-free p
level-free (S.Ex p) = level-free p
level-free _ = true

private
  length-terms : ∀ {a b} (κ : Closing.Val a b) (ts : List (S.Tm a)) → length (terms κ ts) ≡ length ts
  length-terms κ [] = refl
  length-terms κ (t ∷ ts) = cong suc (length-terms κ ts)

  both-true : ∀ b {c} → b ∧ c ≡ true → (b ≡ true) × (c ≡ true)
  both-true true e = refl , e

  nothing-typed : ∀ {p n} → is-nothing (typed p n) ≡ true → typed p n ≡ nothing
  nothing-typed {p} {n} e with typed p n
  ... | nothing = refl

  stage-free :
    ∀ {a b} (κ : Closing.Val a b) (p : Fm a) → level-free p ≡ true
    → ∀ β γ β′ γ′ → staged β γ (form κ p) ≡ staged β′ γ′ (form κ p)
  stage-free κ (S.Equal s t) _ β γ β′ γ′ = refl
  stage-free κ (S.Atomic p ts) e β γ β′ γ′ =
    trans (staged-pos-base {β = β} {γ} (typed-none))
      (sym (staged-pos-base {β = β′} {γ′} typed-none))
    where
      typed-none : typed p (length (terms κ ts)) ≡ nothing
      typed-none = trans (cong (typed p) (length-terms κ ts)) (nothing-typed e)
  stage-free κ S.Bot _ β γ β′ γ′ = refl
  stage-free κ (S.And p q) e β γ β′ γ′ with both-true (level-free p) e
  ... | ep , eq′ = cong₂ and (stage-free κ p ep β γ β′ γ′) (stage-free κ q eq′ β γ β′ γ′)
  stage-free κ (S.Or p q) e β γ β′ γ′ with both-true (level-free p) e
  ... | ep , eq′ = cong₂ or (stage-free κ p ep β γ β′ γ′) (stage-free κ q eq′ β γ β′ γ′)
  stage-free κ (S.Imp p q) e β γ β′ γ′ with both-true (level-free p) e
  ... | ep , eq′ =
    cong₂ or
      (trans (sym (staged-~ γ β (form κ p)))
        (trans (cong ~_ (stage-free κ p ep γ β γ′ β′)) (staged-~ γ′ β′ (form κ p))))
      (stage-free κ q eq′ β γ β′ γ′)
  stage-free κ (S.All p) e β γ β′ γ′ = cong all (stage-free (↑ κ) p e β γ β′ γ′)
  stage-free κ (S.Ex p) e β γ β′ γ′ = cong ex (stage-free (↑ κ) p e β γ β′ γ′)

-- The order, read at no stage.
order : Trees → Fm 2 → SForm 2
order η Prec = staged 𝟘 𝟘 (form (↑ (↑ ⟪ η ⟫)) Prec)

-- Transfinite induction, read at stages from 0, is that of `LevelBounded`.

private
  one-untyped : ∀ p → typed p 1 ≡ nothing
  one-untyped S.Evaluates = refl
  one-untyped (S.SameType (+ zero)) = refl
  one-untyped (S.SameType (+ suc _)) = refl
  one-untyped (S.SameType -[1+ _ ]) = refl
  one-untyped (S.SameMember (+ zero)) = refl
  one-untyped (S.SameMember (+ suc _)) = refl
  one-untyped (S.SameMember -[1+ _ ]) = refl

ti-read :
  ∀ η Prec p₀ τ → staged 𝟘 τ (close η (TI Prec p₀))
    ≡ B.Bounded.TI η p₀ (told-base η p₀) (staged τ 𝟘 (form (↑ (↑ ⟪ η ⟫)) Prec))
ti-read η Prec p₀ τ =
  cong₂ or (cong ex (cong₂ and (cong all (cong₂ or premise atom⁺)) atom⁻)) (cong all atom⁺)
  where
    P′ = form (↑ (↑ ⟪ η ⟫)) Prec

    premise : staged 𝟘 τ (T.~ T.~ T.~ P′) ≡ ~ staged τ 𝟘 P′
    premise = trans (sym (staged-~ τ 𝟘 (T.~ T.~ P′))) (cong (λ A → ~ staged τ 𝟘 A) (T.~~ P′))

    atom⁺ : ∀ {m} → staged 𝟘 τ (T.pos p₀ (T.var {suc m} Data.Fin.zero ∷ [])) ≡ pos (base p₀) (T.var Data.Fin.zero ∷ [])
    atom⁺ = staged-pos-base {β = 𝟘} {γ = τ} (one-untyped p₀)

    atom⁻ : ∀ {m} → staged 𝟘 τ (T.neg p₀ (T.var {suc m} Data.Fin.zero ∷ [])) ≡ neg (base p₀) (T.var Data.Fin.zero ∷ [])
    atom⁻ = staged-neg-base {β = 𝟘} {γ = τ} (one-untyped p₀)

-- Induction along no order as long as φ(ε₀, 0), an order with no atom of
-- level 0 being read with the atoms decided as they are.

not-along-φ-ε₀-level-zero :
  Raises → ∀ Prec p₀ → level-free Prec ≡ true → ∀ π → level-zero π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → ∀ η (f : O → Tree)
  → ¬ (∀ {β γ} → β < γ → γ < φ ε₀ 𝟘 → B.Bounded._≺_ η p₀ (told-base η p₀) (order η Prec) (f β) (f γ))
not-along-φ-ε₀-level-zero raises Prec p₀ free π used accepted η with cut-free-level-zero π used accepted
... | h , _ , ρ , d =
  B.Bounded.not-along-φ-ε₀ η p₀ (told-base η p₀) (order η Prec)
    (Tr.τ-below-ε₀ η raises a) (<-trans (Tr.Hgt-below-ε₀ η raises (Tr.τ-below-ε₀ η raises a)) (<φ {ε₀} {𝟘}))
    (subst (λ A → LevelKernel.⊢[_,_]_ η (Tr.Hgt η raises τ) ω^⟨ τ ⟩ (A ∷ []))
      (trans (ti-read η Prec p₀ τ)
        (cong (B.Bounded.TI η p₀ (told-base η p₀)) (stage-free (↑ (↑ ⟪ η ⟫)) Prec free τ 𝟘 𝟘 𝟘)))
      (Tr.translate η raises (d η) split 𝟘))
    (λ ())
  where
    a = CutElimination.tower ρ h
    τ = Tr.τ η raises a 𝟘

    split : Tr.Split η raises _ _
    split (here e) = inj₁ (here e)
    split (there (here refl)) = inj₂ (Tr.closure-axf η raises (here refl))
    split (there (there (here refl))) = inj₂ (Tr.closure-axf η raises (there (here refl)))
    split (there (there (there (here refl)))) = inj₂ (Tr.closure-axf η raises (there (there (here refl))))
    split (there (there (there (there (here refl))))) =
      inj₂ (Tr.closure-axf η raises (there (there (there (here refl)))))
