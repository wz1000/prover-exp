{-# OPTIONS --safe #-}

-- The proofs of level 0 as infinitary derivations, with the closure of the
-- type predicates of level 0 assumed.
--
-- The fragment has every rule, a predicate folded only when it is
-- evaluation or a type predicate of level 0, and a type predicate of level
-- 0 unfolded only at a first argument every instance of which is no Pi,
-- Isect, Sigma or Set over a domain other than Nat and Tree, as its shape
-- shows (`LevelFamilies.rigid`). In the calculus of `Tait` an
-- atom of evaluation with four arguments is decided by evaluating, one of
-- a type predicate of another level with as many arguments as its
-- predicate is false, and the atoms of the type predicates of level 0 are
-- left open. A proof of the fragment is then a derivation of what it
-- proves beside the negations of its hypotheses and of four closure
-- axioms: that each type predicate of level 0 holds where its clauses do,
-- and its clauses where it holds and its first argument is so, a premise
-- made of equations only. Folding or unfolding an atom of level 0
-- is an instance of one of them; the other rules are those of `Embedding`
-- applied with the four among the hypotheses, and evaluation is as in
-- `WithEvaluation`. Cut elimination keeps the four in the sequent, and
-- leaves a derivation in which they are used only through such instances.
module Base.Levels.LevelEmbedding where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Integer using (+_; -[1+_])
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s) renaming (_<_ to _<ⁿ_; _≤_ to _≤ⁿ_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; 𝟘; 𝟙; ω²; _⊕_; fin; ≤-<; ≤⊕; ⊕≤; <⊕𝟙; ω^-sum; fin-mono)
open import Shared.Ordinals.Cantor as Cantor using (fin<ω; ω<ω²; <-trans)
open import Shared.ProofTheory.Closing as Closing
open import Shared.ProofTheory.CutElimination as CutElimination using (tower; cut-free)
open import Shared.Evaluation.Decision as Decision using (evaluates?)
open import Shared.Kernel.Definition as Definition using (arity; unfold; place; fold1; disjunct; evaluation; clauses)
open import Shared.ProofTheory.Embedding as Embedding using (negs; Embeds; step-embeds)
open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; eval-sound)
import Shared.Evaluation.Evaluates as Evaluates
open import Shared.Evaluation.Evaluator as Evaluator using (eval)
open import Shared.Kernel.Names as Names using (Name; named; slot)
open import Base.Programs.Passed as Passed
open import Shared.Kernel.Rules as Rules using (delete; forPairs)
open import Shared.Reflection.FirstOrder as FirstOrder using (allowed)
import Shared.Semantics.Semantics as Semantics
open Semantics Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) using (⟦_⟧; ⟦_⟧ᵗ; embed-sem; subst-sem)
open import Shared.Kernel.Step as Step
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Var; Pred; Evaluates; SameType; SameMember; bound; free; numeral)
open S.Tree
open S.Tm
open S.Fm
open import Shared.ProofTheory.Tait as Tait
open import Shared.ProofTheory.Truth as Truth using (Decided; ruled; ruled-subst; module Model)
open import Base.Levels.LevelFamilies using (Soft; Binder; pi; isect; sigma; set; Base; base-nat; base-tree; former′; rigid; rigid-soft)
open import Data.String using (String)
import Base.Levels.LevelUsing as LevelUsing
open import Base.Ordinals.UpperBound as UpperBound using (Refutes; Holds-in; Reading)
open import Shared.Reflection.WithEvaluation as WithEvaluation using (derivable; held)

private
  variable
    n : ℕ
    Γ : Seq
    ρ : ℕ

-- Decided: evaluation, and the type predicates of the levels other than 0.
outside : Decided
outside Evaluates k = does (k ≟ᴺ 4)
outside (SameType (+ zero)) k = false
outside (SameType (+ suc _)) k = does (k ≟ᴺ 2)
outside (SameType -[1+ _ ]) k = does (k ≟ᴺ 2)
outside (SameMember (+ zero)) k = false
outside (SameMember (+ suc _)) k = does (k ≟ᴺ 3)
outside (SameMember -[1+ _ ]) k = does (k ≟ᴺ 3)

private
  holds : Pred → List Tree → Set
  holds = Semantics.holds Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥)

  tell : ∀ p vs → Dec (holds p vs)
  tell Evaluates (k ∷ r ∷ c ∷ v ∷ []) = evaluates? k r c v
  tell Evaluates [] = no λ ()
  tell Evaluates (_ ∷ []) = no λ ()
  tell Evaluates (_ ∷ _ ∷ []) = no λ ()
  tell Evaluates (_ ∷ _ ∷ _ ∷ []) = no λ ()
  tell Evaluates (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) = no λ ()
  tell (SameType _) [] = no λ ()
  tell (SameType _) (_ ∷ []) = no λ ()
  tell (SameType _) (_ ∷ _ ∷ []) = no λ ()
  tell (SameType _) (_ ∷ _ ∷ _ ∷ _) = no λ ()
  tell (SameMember _) [] = no λ ()
  tell (SameMember _) (_ ∷ []) = no λ ()
  tell (SameMember _) (_ ∷ _ ∷ []) = no λ ()
  tell (SameMember _) (_ ∷ _ ∷ _ ∷ []) = no λ ()
  tell (SameMember _) (_ ∷ _ ∷ _ ∷ _ ∷ _) = no λ ()

module Std = Model Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) outside (λ p vs _ → tell p vs)

open Std using (Sought; told; ex; or′; plain′; no-pair; and′; env)

-- The atoms so decided.
by-outside : Atoms
by-outside = record
  { Fact = Reading.neg-false Std.model
  ; Fiction = Reading.pos-false Std.model
  ; never-both = λ (_ , h) (_ , n) → n h
  }

-- Evaluation, as in `WithEvaluation`.

private
  plainly : ∀ {n} {p : Fm n} → Truth.plain outside p ≡ true → Sought p
  plainly d = told (plain′ d)

  sought : ∀ args → Sought (unfold Evaluates args)
  sought args =
    or′ (ex (ex (ex (plainly refl))))
      (or′ (ex (ex (ex (ex (ex (plainly refl))))))
      (or′ (ex (ex (ex (plainly refl))))
      (or′ (ex (ex (ex (ex (ex (ex (plainly refl)))))))
      (or′ (ex (ex (ex (ex (ex (plainly refl))))))
      (or′ (ex (ex (ex (ex (ex (ex (ex (ex (plainly refl)))))))))
      (or′ (ex (ex (ex (ex (ex (ex (plainly refl)))))))
      (or′ (ex (ex (ex (ex (ex (ex (ex (ex (plainly refl)))))))))
      (or′ (ex (ex (ex (ex (ex (ex (ex (told split-atom))))))))
      (or′ (ex (ex (ex (ex (ex (ex (ex (ex (plainly refl)))))))))
        (ex (ex (ex (ex (ex (ex (ex (ex (ex (plainly refl)))))))))))))))))))
    where
      split-atom =
        and′ (plain′ refl) (and′ (plain′ refl) (and′ (plain′ refl) (and′ (plain′ refl)
          (and′ (plain′ refl) (and′ (no-pair 1F) (plain′ refl))))))

  module Fixed = Evaluates (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥)

  four : ∀ (args : List (Tm 0)) → length args ≡ 4 → outside Evaluates (length args) ≡ true
  four args l rewrite l = refl

  ruled-unfold : ∀ args → ruled outside (unfold Evaluates args) ≡ true
  ruled-unfold args = ruled-subst outside (place args) (fold1 Or (map disjunct evaluation))

  fact-of : ∀ η args → length args ≡ 4 → ⟦ Atomic Evaluates args ⟧ (env η)
    → Fact by-outside Evaluates (terms ⟪ η ⟫ args)
  fact-of η args l h with Std.true-is-held η (Atomic Evaluates args) (four args l) h
  ... | UpperBound.atom⁻ x = x

  fiction-of : ∀ η args → length args ≡ 4 → ¬ ⟦ Atomic Evaluates args ⟧ (env η)
    → Fiction by-outside Evaluates (terms ⟪ η ⟫ args)
  fiction-of η args l n with Std.false-refuted (Atomic Evaluates args) (four args l) (Std.agrees η) n
  ... | UpperBound.atom⁺ x = x

  unfold-held : ∀ η args → length args ≡ 4 → ⟦ Atomic Evaluates args ⟧ (env η)
    → Holds-in Std.model (close η (unfold Evaluates args))
  unfold-held η args l h =
    Std.true-is-held η (unfold Evaluates args) (ruled-unfold args) (proj₂ (Fixed.unfolds args l (env η)) h)

  unfold-refuted : ∀ η args → length args ≡ 4 → ¬ ⟦ Atomic Evaluates args ⟧ (env η)
    → Refutes Std.model (close η (unfold Evaluates args))
  unfold-refuted η args l n =
    Std.sought-refuted (sought args) (Std.agrees η) λ u → n (proj₁ (Fixed.unfolds args l (env η)) u)

  holding :
    ∀ {Δ k} η p → Holds-in Std.model (close η p) → by-outside ⊢[ fin (suc (depth p)) ∣ k ] close η p ∷ Δ
  holding {Γ} {ρ} η p r =
    subst (λ k → by-outside ⊢[ fin (suc k) ∣ ρ ] close η p ∷ Γ) (rank-form ⟪ η ⟫ p)
      (held (λ x → x) (λ x → x) r)

  refuting :
    ∀ {Δ k} η p → Refutes Std.model (close η p) → by-outside ⊢[ fin (suc (depth p)) ∣ k ] ~ close η p ∷ Δ
  refuting {Γ} {ρ} η p r =
    subst (λ k → by-outside ⊢[ fin (suc k) ∣ ρ ] ~ close η p ∷ Γ) (rank-form ⟪ η ⟫ p)
      (derivable (λ x → x) (λ x → x) r)

  E₀ : Sequent → Set
  E₀ = Embeds by-outside

  small : ∀ {α β} → α < ω² → β < ω² → α ⊕ β < ω²
  small = ω^-sum

  small-fin : ∀ k → fin k < ω²
  small-fin k = <-trans (fin<ω k) ω<ω²

  firstˢ : ∀ α β → α < α ⊕ β ⊕ 𝟙
  firstˢ α β = ≤-< (≤⊕ α β) (<⊕𝟙 (α ⊕ β))

  secondˢ : ∀ α β → β < α ⊕ β ⊕ 𝟙
  secondˢ α β = ≤-< (⊕≤ α β) (<⊕𝟙 (α ⊕ β))

  unfolding-evaluation :
    ∀ {g} args → length args ≡ 4 → E₀ (g ⊦ Atomic Evaluates args) → E₀ (g ⊦ unfold Evaluates args)
  unfolding-evaluation {g} args l (h , sh , ρ , d) = h ⊕ H , small sh (small-fin _) , ρ , by-cases
    where
      H = fin (suc (depth (unfold Evaluates args)))

      by-cases : ∀ η → by-outside ⊢[ h ⊕ H ∣ ρ ] close η (unfold Evaluates args) ∷ negs η g
      by-cases η with Std.decide-plain (Atomic Evaluates args) (four args l) (env η)
      ... | yes t = raise (⊕≤ h H) (holding η (unfold Evaluates args) (unfold-held η args l t))
      ... | no f = raise (≤⊕ h H) (weaken there (drop (pos (fiction-of η args l f)) (λ m → m) (d η)))

  folding-evaluation :
    ∀ {g} args → length args ≡ 4 → E₀ (g ⊦ unfold Evaluates args) → E₀ (g ⊦ Atomic Evaluates args)
  folding-evaluation {g} args l (h , sh , ρ , d) =
    h ⊕ H ⊕ 𝟙 , small (small sh (small-fin _)) (small-fin 1) , ρ ⊔ suc D , by-cases
    where
      D = depth (unfold Evaluates args)
      H = fin (suc D)

      by-cases : ∀ η → by-outside ⊢[ h ⊕ H ⊕ 𝟙 ∣ ρ ⊔ suc D ] close η (Atomic Evaluates args) ∷ negs η g
      by-cases η with Std.decide-plain (Atomic Evaluates args) (four args l) (env η)
      ... | yes t = fact (here refl) (fact-of η args l t)
      ... | no f =
        cut (close η (unfold Evaluates args)) below
          (firstˢ h H)
          (weaken (λ { (here e) → here e ; (there m) → there (there m) }) (widen (ℕₚ.m≤m⊔n ρ (suc D)) (d η)))
          (secondˢ h H) (refuting η (unfold Evaluates args) (unfold-refuted η args l f))
        where
          below : rank (close η (unfold Evaluates args)) <ⁿ ρ ⊔ suc D
          below = subst (λ k → suc k ≤ⁿ ρ ⊔ suc D) (sym (rank-form ⟪ η ⟫ (unfold Evaluates args))) (ℕₚ.m≤n⊔m ρ (suc D))

  run-fact :
    ∀ η {budget r code v depth} → eval budget r code ≡ just (v , depth)
    → Fact by-outside Evaluates (terms ⟪ η ⟫ (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []))
  run-fact η {budget} {r} {code} {v} {depth} ran =
    fact-of η (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []) refl evaluated
    where
      evaluated : ⟦ Atomic Evaluates (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []) ⟧ (env η)
      evaluated
        rewrite embed-sem (numeral depth) (env η) | embed-sem r (env η) | embed-sem code (env η) | embed-sem v (env η)
        = eval-sound budget r code ran

-- The clauses of the type predicates of level 0, with their arguments
-- bound.

Tˡ Mˡ : Pred
Tˡ = SameType (+ zero)
Mˡ = SameMember (+ zero)

-- The disjunction of the clauses, its arguments the names of their
-- places.
clauses-of : Pred → Fm 0
clauses-of p = fold1 Or (map disjunct (clauses p))

private
  # : Data.Fin.Fin n → Tm n
  # i = var (bound i)

  as-two : Var 0 → Tm 2
  as-two (free (slot zero)) = # 1F
  as-two (free (slot (suc zero))) = # 0F
  as-two (free x) = var (free x)

  as-three : Var 0 → Tm 3
  as-three (free (slot zero)) = # 2F
  as-three (free (slot (suc zero))) = # 1F
  as-three (free (slot (suc (suc zero)))) = # 0F
  as-three (free x) = var (free x)

clauses₂ : Fm 2
clauses₂ = S.subst as-two (clauses-of Tˡ)

clauses₃ : Fm 3
clauses₃ = S.subst as-three (clauses-of Mˡ)

-- The type predicates of level 0 hold where their clauses do, and their
-- clauses where they hold.
typed₂ : Fm 2
typed₂ = Atomic Tˡ (# 1F ∷ # 0F ∷ [])

membered₃ : Fm 3
membered₃ = Atomic Mˡ (# 2F ∷ # 1F ∷ # 0F ∷ [])

-- The first argument is no family of types over a domain other than Nat
-- and Tree: an atom of level 0 is unfolded only then.

private
  family-at : String → Fm 2
  family-at s =
    Imp (Equal (var (free (slot 0))) (atom s ∙ (# 1F ∙ (# 0F ∙ atom "Nil"))))
      (Or (Equal (# 1F) (atom "Nat")) (Equal (# 1F) (atom "Tree")))

soft-at : Fm 0
soft-at = All (All (And (family-at "Pi") (And (family-at "Isect") (And (family-at "Sigma") (family-at "Set")))))

soft₂ : Fm 2
soft₂ = S.subst as-two soft-at

soft₃ : Fm 3
soft₃ = S.subst as-three soft-at

closure : List (Fm 0)
closure =
  All (All (Imp clauses₂ typed₂))
    ∷ All (All (Imp soft₂ (Imp typed₂ clauses₂)))
    ∷ All (All (All (Imp clauses₃ membered₃)))
    ∷ All (All (All (Imp soft₃ (Imp membered₃ clauses₃))))
    ∷ []

-- They name no name.
closure-fresh : ∀ x → any (mentions x) closure ≡ false
closure-fresh x = refl

-- The clauses at two trees, and at three.

Z₂ : Tree → Tree → Form 2 → Form 0
Z₂ s t A = substᶠ (t ▸) (substᶠ (⇑ (s ▸)) A)

Z₃ : Tree → Tree → Tree → Form 3 → Form 0
Z₃ s t u A = substᶠ (u ▸) (substᶠ (⇑ (t ▸)) (substᶠ (⇑ (⇑ (s ▸))) A))

private
  wk-wk-lift : ∀ {m} (u : Tree) → wk {suc m} (wk {m} (lift u)) ≡ lift u
  wk-wk-lift u = trans (cong wk (wk-lift u)) (wk-lift u)

  wk³-lift : ∀ {m} (u : Tree) → wk {suc (suc m)} (wk {suc m} (wk {m} (lift u))) ≡ lift u
  wk³-lift u = trans (cong wk (wk-wk-lift u)) (wk-lift u)

-- The clauses of a type predicate of level 0 closed at two terms are
-- those at the trees they are.
instance₂ :
  ∀ η (a b : Tm 0) (C : Fm 0)
  → Z₂ (val η a) (val η b) (form (↑ (↑ ⟪ η ⟫)) (S.subst as-two C)) ≡ close η (S.subst (place (a ∷ b ∷ [])) C)
instance₂ η a b C =
  trans (cong (Z₂ s t) (form-subst (↑ (↑ ⟪ η ⟫)) as-two C))
    (trans (cong (substᶠ (t ▸)) (substᶠ-form (⇑ (s ▸)) _ C))
      (trans (substᶠ-form (t ▸) _ C)
        (trans (form-cong alike C) (sym (form-subst ⟪ η ⟫ (place (a ∷ b ∷ [])) C)))))
  where
    s = val η a
    t = val η b

    alike :
      ∀ x → sub (t ▸) (sub (⇑ (s ▸)) (termᵗ (↑ (↑ ⟪ η ⟫)) (as-two x)))
        ≡ termᵗ ⟪ η ⟫ (place (a ∷ b ∷ []) x)
    alike (free (slot zero)) = trans (ground (wk-lift s) (t ▸)) (sym (term-val a))
    alike (free (slot (suc zero))) = sym (term-val b)
    alike (free (slot (suc (suc i)))) =
      ground (ground (wk-wk-lift (η (slot (suc (suc i))))) (⇑ (s ▸))) (t ▸)
    alike (free (named y)) = ground (ground (wk-wk-lift (η (named y))) (⇑ (s ▸))) (t ▸)

instance₃ :
  ∀ η (a b c : Tm 0) (C : Fm 0)
  → Z₃ (val η a) (val η b) (val η c) (form (↑ (↑ (↑ ⟪ η ⟫))) (S.subst as-three C))
    ≡ close η (S.subst (place (a ∷ b ∷ c ∷ [])) C)
instance₃ η a b c C =
  trans (cong (Z₃ s t u) (form-subst (↑ (↑ (↑ ⟪ η ⟫))) as-three C))
    (trans (cong (λ A → substᶠ (u ▸) (substᶠ (⇑ (t ▸)) A)) (substᶠ-form (⇑ (⇑ (s ▸))) _ C))
      (trans (cong (substᶠ (u ▸)) (substᶠ-form (⇑ (t ▸)) _ C))
        (trans (substᶠ-form (u ▸) _ C)
          (trans (form-cong alike C) (sym (form-subst ⟪ η ⟫ (place (a ∷ b ∷ c ∷ [])) C))))))
  where
    s = val η a
    t = val η b
    u = val η c

    alike :
      ∀ x → sub (u ▸) (sub (⇑ (t ▸)) (sub (⇑ (⇑ (s ▸))) (termᵗ (↑ (↑ (↑ ⟪ η ⟫))) (as-three x))))
        ≡ termᵗ ⟪ η ⟫ (place (a ∷ b ∷ c ∷ []) x)
    alike (free (slot zero)) =
      trans (ground (ground (wk-wk-lift s) (⇑ (t ▸))) (u ▸)) (sym (term-val a))
    alike (free (slot (suc zero))) = trans (ground (wk-lift t) (u ▸)) (sym (term-val b))
    alike (free (slot (suc (suc zero)))) = sym (term-val c)
    alike (free (slot (suc (suc (suc i))))) =
      ground (ground (ground (wk³-lift (η (slot (suc (suc (suc i)))))) (⇑ (⇑ (s ▸)))) (⇑ (t ▸))) (u ▸)
    alike (free (named y)) =
      ground (ground (ground (wk³-lift (η (named y))) (⇑ (⇑ (s ▸)))) (⇑ (t ▸))) (u ▸)

-- At a first argument that is soft, that premise holds, and is derived.

private
  sem-val : ∀ η (a : Tm 0) → ⟦ a ⟧ᵗ (env η) ≡ val η a
  sem-val η (atom s) = refl
  sem-val η (l ∙ r) = cong₂ _∙_ (sem-val η l) (sem-val η r)
  sem-val η (var (free x)) = refl

  base-or : ∀ {d} → Base d → (d ≡ atom "Nat") ⊎ (d ≡ atom "Tree")
  base-or base-nat = inj₁ refl
  base-or base-tree = inj₂ refl

  soft-true : ∀ η (a : Tm 0) rest → Soft (val η a) → ⟦ S.subst (place (a ∷ rest)) soft-at ⟧ (env η)
  soft-true η a rest sft =
    proj₂ (subst-sem (place (a ∷ rest)) soft-at (env η)) λ d f → case pi , case isect , case sigma , case set
    where
      case : ∀ {s d f} → Binder s → ⟦ a ⟧ᵗ (env η) ≡ former′ s d f → (d ≡ atom "Nat") ⊎ (d ≡ atom "Tree")
      case b e = base-or (sft b (trans (sym (sem-val η a)) e))

  soft-derived :
    ∀ {Δ k} η (a : Tm 0) rest → Soft (val η a)
    → by-outside ⊢[ fin (suc (depth (S.subst (place (a ∷ rest)) soft-at))) ∣ k ]
        close η (S.subst (place (a ∷ rest)) soft-at) ∷ Δ
  soft-derived η a rest sft =
    holding η (S.subst (place (a ∷ rest)) soft-at)
      (Std.true-is-held η (S.subst (place (a ∷ rest)) soft-at) (ruled-subst outside (place (a ∷ rest)) soft-at)
        (soft-true η a rest sft))

-- What the fragment proves, with the closure among the hypotheses.

E : Sequent → Set
E (g ⊦ p) = E₀ (g ++ closure ⊦ p)

private
  -- Hypotheses among others.
  infix 4 _⊑_

  _⊑_ : List (Fm 0) → List (Fm 0) → Set
  g ⊑ g′ = ∀ {h} → h ∈ g → h ∈ g′

  negs-∈ : ∀ η {h g} → h ∈ g → ~ close η h ∈ negs η g
  negs-∈ η (here refl) = here refl
  negs-∈ η (there m) = there (negs-∈ η m)

  negs-⊑ : ∀ η {g g′} → g ⊑ g′ → negs η g ⊆ negs η g′
  negs-⊑ η {h ∷ g} s (here refl) = negs-∈ η (s (here refl))
  negs-⊑ η {h ∷ g} s (there m) = negs-⊑ η (λ m′ → s (there m′)) m

  grow : ∀ g g′ p → g ⊑ g′ → E₀ (g ⊦ p) → E₀ (g′ ⊦ p)
  grow g g′ p s (h , sh , ρ , d) = h , sh , ρ , λ η → weaken (keep (negs-⊑ η s)) (d η)

  delete-⊑ : ∀ p g → delete p g ⊑ g
  delete-⊑ p (h ∷ g) m with h ≟ᶠ p
  ... | yes _ = there (delete-⊑ p g m)
  delete-⊑ p (h ∷ g) (here e) | no _ = here e
  delete-⊑ p (h ∷ g) (there m) | no _ = there (delete-⊑ p g m)

  delete-++ : ∀ p g d → delete p (g ++ d) ⊑ delete p g ++ d
  delete-++ p [] d m = delete-⊑ p d m
  delete-++ p (h ∷ g) d m with h ≟ᶠ p
  ... | yes _ = delete-++ p g d m
  delete-++ p (h ∷ g) d (here e) | no _ = here e
  delete-++ p (h ∷ g) d (there m) | no _ = there (delete-++ p g d m)

  -- The two contexts of a rule, each with the closure, as one with it.
  joined : ∀ g d → (g ++ closure) ++ (d ++ closure) ⊑ (g ++ d) ++ closure
  joined g d m with ∈-++⁻ (g ++ closure) m
  ... | inj₂ m′ with ∈-++⁻ d m′
  ...   | inj₁ md = ∈-++⁺ˡ (∈-++⁺ʳ g md)
  ...   | inj₂ mc = ∈-++⁺ʳ (g ++ d) mc
  joined g d m | inj₁ m′ with ∈-++⁻ g m′
  ...   | inj₁ mg = ∈-++⁺ˡ (∈-++⁺ˡ mg)
  ...   | inj₂ mc = ∈-++⁺ʳ (g ++ d) mc

  any-++ : ∀ (P : Fm 0 → Bool) g d → any P g ≡ false → any P d ≡ false → any P (g ++ d) ≡ false
  any-++ P [] d _ e = e
  any-++ P (h ∷ g) d e e′ with both-false (P h) e
  ... | eh , eg rewrite eh = any-++ P g d eg e′

  member-false : ∀ (P : Fm 0 → Bool) g′ {h} → h ∈ g′ → any P g′ ≡ false → P h ≡ false
  member-false P (h′ ∷ g′) (here refl) e = proj₁ (both-false (P h′) e)
  member-false P (h′ ∷ g′) (there m) e = member-false P g′ m (proj₂ (both-false (P h′) e))

  any-⊑ : ∀ (P : Fm 0 → Bool) g g′ → g ⊑ g′ → any P g′ ≡ false → any P g ≡ false
  any-⊑ P [] g′ s e = refl
  any-⊑ P (h ∷ g) g′ s e rewrite member-false P g′ (s (here refl)) e = any-⊑ P g g′ (λ m → s (there m)) e

  cond : ∀ {b} {x : Maybe Sequent} → b ≡ true → (if b then x else nothing) ≡ x
  cond refl = refl

  cond′ : ∀ {b} {x : Maybe Sequent} → b ≡ false → (if b then nothing else x) ≡ x
  cond′ refl = refl

  -- An atom of a type predicate of another level is false.
  void :
    ∀ {g} p args q → (∀ η → Fiction by-outside p (terms ⟪ η ⟫ args)) → E (g ⊦ Atomic p args) → E (g ⊦ q)
  void p args q f (h , sh , ρ , d) = h , sh , ρ , λ η → weaken there (drop (pos (f η)) (λ m → m) (d η))

  three : ∀ α → α < α ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙
  three α = <-trans (<⊕𝟙 α) (<-trans (<⊕𝟙 (α ⊕ 𝟙)) (<⊕𝟙 (α ⊕ 𝟙 ⊕ 𝟙)))

  small-3 : ∀ {α} → α < ω² → α ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 < ω²
  small-3 s = small (small (small s (small-fin 1)) (small-fin 1)) (small-fin 1)

  -- The closure axioms among the negated hypotheses.
  axiom-at : ∀ η g {h} → h ∈ closure → ~ close η h ∈ negs η (g ++ closure)
  axiom-at η g m = negs-∈ η (∈-++⁺ʳ g m)

-- Folding and unfolding a type predicate of level 0: an instance of a
-- closure axiom.

private
  fold-type : ∀ {g} a b → E (g ⊦ unfold Tˡ (a ∷ b ∷ [])) → E (g ⊦ Atomic Tˡ (a ∷ b ∷ []))
  fold-type {g} a b (h , sh , ρ , d) = h ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 , small-3 sh , ρ , λ η →
    some (there (axiom-at η g (here refl))) (val η a) (<⊕𝟙 _)
      (some (here refl) (val η b) (<⊕𝟙 _)
        (both (here refl)
          (<⊕𝟙 h) (weaken (keep (λ m → there (there (there m))))
            (subst (λ C → by-outside ⊢[ h ∣ ρ ] C ∷ negs η (g ++ closure)) (sym (unfolded η)) (d η)))
          (<⊕𝟙 h) (clash (there (there (there (here (cong (pos Tˡ) (sym (atoms η))))))) (here refl))))
    where
      F = λ η → form (↑ (↑ ⟪ η ⟫)) clauses₂

      unfolded : ∀ η → Z₂ (val η a) (val η b) (~ ~ F η) ≡ close η (unfold Tˡ (a ∷ b ∷ []))
      unfolded η = trans (cong (Z₂ (val η a) (val η b)) (~~ (F η))) (instance₂ η a b (clauses-of Tˡ))

      atoms : ∀ η → termᵗ ⟪ η ⟫ a ∷ termᵗ ⟪ η ⟫ b ∷ [] ≡ sub (val η b ▸) (wk (lift (val η a))) ∷ lift (val η b) ∷ []
      atoms η = cong₂ _∷_ (trans (term-val a) (sym (ground (wk-lift (val η a)) (val η b ▸))))
        (cong (_∷ []) (term-val b))

  unfold-type :
    ∀ {g} a b → (∀ η → Soft (val η a)) → E (g ⊦ Atomic Tˡ (a ∷ b ∷ [])) → E (g ⊦ unfold Tˡ (a ∷ b ∷ []))
  unfold-type {g} a b sft (h , sh , ρ , d) =
    I ⊕ H′ ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 , small (small (small (small I-small (small-fin k′)) (small-fin 1)) (small-fin 1)) (small-fin 1) ,
    ρ , λ η →
      some (there (axiom-at η g (there (here refl)))) (val η a) (<⊕𝟙 _)
        (some (here refl) (val η b) (<⊕𝟙 _)
          (both (here refl)
            (secondˢ I H′) (premise η)
            (firstˢ I H′)
              (both (here refl)
                (≤-< (≤⊕ h H) (<⊕𝟙 _)) (weaken (keep (λ m → there (there (there (there m)))))
                  (subst (λ C → by-outside ⊢[ h ∣ ρ ] pos Tˡ C ∷ negs η (g ++ closure)) (atoms η) (d η)))
                (≤-< (⊕≤ h H) (<⊕𝟙 _))
                  (excluded (depth (unfold Tˡ (a ∷ b ∷ [])))
                    (close η (unfold Tˡ (a ∷ b ∷ []))) (ℕₚ.≤-reflexive (rank-form ⟪ η ⟫ (unfold Tˡ (a ∷ b ∷ []))))
                    (there (there (there (there (here refl))))) (here (sym (refuted η)))))))
    where
      k = double (depth (unfold Tˡ (a ∷ b ∷ [])))
      H = fin k
      k′ = suc (depth (S.subst (place (a ∷ b ∷ [])) soft-at))
      H′ = fin k′
      I = (h ⊕ H) ⊕ 𝟙
      I-small : I < ω²
      I-small = small (small sh (small-fin k)) (small-fin 1)
      F = λ η → form (↑ (↑ ⟪ η ⟫)) clauses₂

      softly : ∀ η → Z₂ (val η a) (val η b) (~ ~ form (↑ (↑ ⟪ η ⟫)) soft₂) ≡ close η (S.subst (place (a ∷ b ∷ [])) soft-at)
      softly η = trans (cong (Z₂ (val η a) (val η b)) (~~ (form (↑ (↑ ⟪ η ⟫)) soft₂))) (instance₂ η a b soft-at)

      premise : ∀ η {Δ} → by-outside ⊢[ H′ ∣ ρ ] Z₂ (val η a) (val η b) (~ ~ form (↑ (↑ ⟪ η ⟫)) soft₂) ∷ Δ
      premise η {Δ} =
        subst (λ C → by-outside ⊢[ H′ ∣ ρ ] C ∷ Δ) (sym (softly η)) (soft-derived η a (b ∷ []) (sft η))

      refuted : ∀ η → Z₂ (val η a) (val η b) (~ F η) ≡ ~ close η (unfold Tˡ (a ∷ b ∷ []))
      refuted η =
        trans (cong (substᶠ (val η b ▸)) (~-sub (⇑ (val η a ▸)) (F η)))
          (trans (~-sub (val η b ▸) (substᶠ (⇑ (val η a ▸)) (F η)))
            (cong ~_ (instance₂ η a b (clauses-of Tˡ))))

      atoms : ∀ η → terms ⟪ η ⟫ (a ∷ b ∷ []) ≡ sub (val η b ▸) (wk (lift (val η a))) ∷ lift (val η b) ∷ []
      atoms η = cong₂ _∷_ (trans (term-val a) (sym (ground (wk-lift (val η a)) (val η b ▸))))
        (cong (_∷ []) (term-val b))

  small-4 : ∀ {α} → α < ω² → α ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 < ω²
  small-4 s = small (small-3 s) (small-fin 1)

  at-three : ∀ η (a b c : Tm 0) → terms ⟪ η ⟫ (a ∷ b ∷ c ∷ [])
    ≡ sub (val η c ▸) (sub (⇑ (val η b ▸)) (wk (wk (lift (val η a)))))
      ∷ sub (val η c ▸) (wk (lift (val η b))) ∷ lift (val η c) ∷ []
  at-three η a b c =
    cong₂ _∷_ (trans (term-val a) (sym (ground (ground (wk-wk-lift (val η a)) (⇑ (val η b ▸))) (val η c ▸))))
      (cong₂ _∷_ (trans (term-val b) (sym (ground (wk-lift (val η b)) (val η c ▸))))
        (cong (_∷ []) (term-val c)))

  fold-member :
    ∀ {g} a b c → E (g ⊦ unfold Mˡ (a ∷ b ∷ c ∷ [])) → E (g ⊦ Atomic Mˡ (a ∷ b ∷ c ∷ []))
  fold-member {g} a b c (h , sh , ρ , d) = h ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 , small-4 sh , ρ , λ η →
    some (there (axiom-at η g {All (All (All (Imp clauses₃ membered₃)))} (there (there (here refl))))) (val η a) (<⊕𝟙 _)
      (some (here refl) (val η b) (<⊕𝟙 _)
        (some (here refl) (val η c) (<⊕𝟙 _)
          (both (here refl)
            (<⊕𝟙 h) (weaken (keep (λ m → there (there (there (there m)))))
              (subst (λ C → by-outside ⊢[ h ∣ ρ ] C ∷ negs η (g ++ closure)) (sym (unfolded η)) (d η)))
            (<⊕𝟙 h)
              (clash (there (there (there (there (here (cong (pos Mˡ) (sym (at-three η a b c))))))))
                (here refl)))))
    where
      F = λ η → form (↑ (↑ (↑ ⟪ η ⟫))) clauses₃

      unfolded :
        ∀ η → Z₃ (val η a) (val η b) (val η c) (~ ~ F η) ≡ close η (unfold Mˡ (a ∷ b ∷ c ∷ []))
      unfolded η =
        trans (cong (Z₃ (val η a) (val η b) (val η c)) (~~ (F η))) (instance₃ η a b c (clauses-of Mˡ))

  unfold-member :
    ∀ {g} a b c → (∀ η → Soft (val η a)) → E (g ⊦ Atomic Mˡ (a ∷ b ∷ c ∷ [])) → E (g ⊦ unfold Mˡ (a ∷ b ∷ c ∷ []))
  unfold-member {g} a b c sft (h , sh , ρ , d) =
    I ⊕ H′ ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 ,
    small (small (small (small (small I-small (small-fin k′)) (small-fin 1)) (small-fin 1)) (small-fin 1)) (small-fin 1) ,
    ρ , λ η →
      some (there (axiom-at η g {All (All (All (Imp soft₃ (Imp membered₃ clauses₃))))} (there (there (there (here refl))))))
        (val η a) (<⊕𝟙 _)
        (some (here refl) (val η b) (<⊕𝟙 _)
          (some (here refl) (val η c) (<⊕𝟙 _)
            (both (here refl)
              (secondˢ I H′) (premise η)
              (firstˢ I H′)
                (both (here refl)
                  (≤-< (≤⊕ h H) (<⊕𝟙 _)) (weaken (keep (λ m → there (there (there (there (there m))))))
                    (subst (λ C → by-outside ⊢[ h ∣ ρ ] pos Mˡ C ∷ negs η (g ++ closure)) (at-three η a b c) (d η)))
                  (≤-< (⊕≤ h H) (<⊕𝟙 _))
                    (excluded (depth (unfold Mˡ (a ∷ b ∷ c ∷ [])))
                      (close η (unfold Mˡ (a ∷ b ∷ c ∷ [])))
                      (ℕₚ.≤-reflexive (rank-form ⟪ η ⟫ (unfold Mˡ (a ∷ b ∷ c ∷ []))))
                      (there (there (there (there (there (here refl)))))) (here (sym (refuted η))))))))
    where
      k = double (depth (unfold Mˡ (a ∷ b ∷ c ∷ [])))
      H = fin k
      k′ = suc (depth (S.subst (place (a ∷ b ∷ c ∷ [])) soft-at))
      H′ = fin k′
      I = (h ⊕ H) ⊕ 𝟙
      I-small : I < ω²
      I-small = small (small sh (small-fin k)) (small-fin 1)
      F = λ η → form (↑ (↑ (↑ ⟪ η ⟫))) clauses₃

      softly :
        ∀ η → Z₃ (val η a) (val η b) (val η c) (~ ~ form (↑ (↑ (↑ ⟪ η ⟫))) soft₃)
          ≡ close η (S.subst (place (a ∷ b ∷ c ∷ [])) soft-at)
      softly η =
        trans (cong (Z₃ (val η a) (val η b) (val η c)) (~~ (form (↑ (↑ (↑ ⟪ η ⟫))) soft₃))) (instance₃ η a b c soft-at)

      premise : ∀ η {Δ} → by-outside ⊢[ H′ ∣ ρ ] Z₃ (val η a) (val η b) (val η c) (~ ~ form (↑ (↑ (↑ ⟪ η ⟫))) soft₃) ∷ Δ
      premise η {Δ} =
        subst (λ C → by-outside ⊢[ H′ ∣ ρ ] C ∷ Δ) (sym (softly η)) (soft-derived η a (b ∷ c ∷ []) (sft η))

      refuted : ∀ η → Z₃ (val η a) (val η b) (val η c) (~ F η) ≡ ~ close η (unfold Mˡ (a ∷ b ∷ c ∷ []))
      refuted η =
        trans (cong (λ A → substᶠ (val η c ▸) (substᶠ (⇑ (val η b ▸)) A)) (~-sub (⇑ (⇑ (val η a ▸))) (F η)))
          (trans (cong (substᶠ (val η c ▸)) (~-sub (⇑ (val η b ▸)) (substᶠ (⇑ (⇑ (val η a ▸))) (F η))))
            (trans (~-sub (val η c ▸) (substᶠ (⇑ (val η b ▸)) (substᶠ (⇑ (⇑ (val η a ▸))) (F η))))
              (cong ~_ (instance₃ η a b c (clauses-of Mˡ)))))

-- Every rule, a predicate folded only when it is evaluation or a type
-- predicate of level 0.
allowedᴸ : Rule ⊤ → Bool
allowedᴸ (Fold Evaluates _ _) = true
allowedᴸ (Fold (SameType (+ zero)) _ _) = true
allowedᴸ (Fold (SameMember (+ zero)) _ _) = true
allowedᴸ (Fold _ _ _) = false
allowedᴸ _ = true

-- A type predicate of level 0 unfolded only at a first argument every
-- instance of which is soft.
admitsᴸ : Rule Sequent → Bool
admitsᴸ (Unfold (_ ⊦ Atomic (SameType (+ zero)) (a ∷ _ ∷ []))) = rigid a
admitsᴸ (Unfold (_ ⊦ Atomic (SameMember (+ zero)) (a ∷ _ ∷ _ ∷ []))) = rigid a
admitsᴸ _ = true

private
  fiction-type : ∀ l η (a b : Tm 0) → l ≢ + zero → Fiction by-outside (SameType l) (terms ⟪ η ⟫ (a ∷ b ∷ []))
  fiction-type (+ zero) η a b d = ⊥-elim (d refl)
  fiction-type (+ suc _) η a b d = refl , λ ()
  fiction-type -[1+ _ ] η a b d = refl , λ ()

  fiction-member :
    ∀ l η (a b c : Tm 0) → l ≢ + zero → Fiction by-outside (SameMember l) (terms ⟪ η ⟫ (a ∷ b ∷ c ∷ []))
  fiction-member (+ zero) η a b c d = ⊥-elim (d refl)
  fiction-member (+ suc _) η a b c d = refl , λ ()
  fiction-member -[1+ _ ] η a b c d = refl , λ ()

  unfold-step :
    ∀ {g} p args → length args ≡ arity p → admitsᴸ (Unfold (g ⊦ Atomic p args)) ≡ true
    → E (g ⊦ Atomic p args) → E (g ⊦ unfold p args)
  unfold-step Evaluates args l _ e = unfolding-evaluation args l e
  unfold-step (SameType (+ zero)) (a ∷ b ∷ []) _ ok e = unfold-type a b (rigid-soft a ok) e
  unfold-step (SameType (+ suc k)) (a ∷ b ∷ []) _ _ e =
    void (SameType (+ suc k)) (a ∷ b ∷ []) (unfold (SameType (+ suc k)) (a ∷ b ∷ []))
      (λ η → fiction-type (+ suc k) η a b λ ()) e
  unfold-step (SameType -[1+ k ]) (a ∷ b ∷ []) _ _ e =
    void (SameType -[1+ k ]) (a ∷ b ∷ []) (unfold (SameType -[1+ k ]) (a ∷ b ∷ []))
      (λ η → fiction-type -[1+ k ] η a b λ ()) e
  unfold-step (SameMember (+ zero)) (a ∷ b ∷ c ∷ []) _ ok e = unfold-member a b c (rigid-soft a ok) e
  unfold-step (SameMember (+ suc k)) (a ∷ b ∷ c ∷ []) _ _ e =
    void (SameMember (+ suc k)) (a ∷ b ∷ c ∷ []) (unfold (SameMember (+ suc k)) (a ∷ b ∷ c ∷ []))
      (λ η → fiction-member (+ suc k) η a b c λ ()) e
  unfold-step (SameMember -[1+ k ]) (a ∷ b ∷ c ∷ []) _ _ e =
    void (SameMember -[1+ k ]) (a ∷ b ∷ c ∷ []) (unfold (SameMember -[1+ k ]) (a ∷ b ∷ c ∷ []))
      (λ η → fiction-member -[1+ k ] η a b c λ ()) e

  fold-step : ∀ {g} p args → allowedᴸ (Fold p args tt) ≡ true → length args ≡ arity p
    → E (g ⊦ unfold p args) → E (g ⊦ Atomic p args)
  fold-step Evaluates args _ l e = folding-evaluation args l e
  fold-step (SameType (+ zero)) (a ∷ b ∷ []) _ _ e = fold-type a b e
  fold-step (SameMember (+ zero)) (a ∷ b ∷ c ∷ []) _ _ e = fold-member a b c e

  -- The rules of the logic, applied with the closure among the
  -- hypotheses.
  logic : ∀ r {s} → allowed (forget r) ≡ true → Premises E r → step r ≡ just s → E s
  logic (Assume p) _ _ refl =
    grow (p ∷ []) (p ∷ closure) p (λ m → ∈-++⁺ˡ m) (step-embeds by-outside (Assume p) refl tt refl)
  logic (ImpI p (g ⊦ q)) _ e refl =
    grow (delete p (g ++ closure)) (delete p g ++ closure) (Imp p q) (delete-++ p g closure)
      (step-embeds by-outside (ImpI p (g ++ closure ⊦ q)) refl e refl)
  logic (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) _ e ok with then-just (does (p ≟ᶠ p′)) ok
  ... | agree , refl =
    grow ((g ++ closure) ++ (d ++ closure)) ((g ++ d) ++ closure) q (joined g d)
      (step-embeds by-outside (ImpE (g ++ closure ⊦ Imp p′ q) (d ++ closure ⊦ p)) refl e (cond agree))
  logic (AndI (g ⊦ p) (d ⊦ q)) _ e refl =
    grow ((g ++ closure) ++ (d ++ closure)) ((g ++ d) ++ closure) (And p q) (joined g d)
      (step-embeds by-outside (AndI (g ++ closure ⊦ p) (d ++ closure ⊦ q)) refl e refl)
  logic (AndE1 (g ⊦ And p q)) _ e refl = step-embeds by-outside (AndE1 (g ++ closure ⊦ And p q)) refl e refl
  logic (AndE2 (g ⊦ And p q)) _ e refl = step-embeds by-outside (AndE2 (g ++ closure ⊦ And p q)) refl e refl
  logic (OrI1 (g ⊦ p) q) _ e refl = step-embeds by-outside (OrI1 (g ++ closure ⊦ p) q) refl e refl
  logic (OrI2 p (g ⊦ q)) _ e refl = step-embeds by-outside (OrI2 p (g ++ closure ⊦ q)) refl e refl
  logic (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) _ e ok with then-just (does (r₁ ≟ᶠ r₂)) ok
  ... | agree , refl =
    grow ((g ++ closure) ++ delete p (d₁ ++ closure) ++ delete q (d₂ ++ closure))
      ((g ++ delete p d₁ ++ delete q d₂) ++ closure) r₁ contexts
      (step-embeds by-outside (OrE (g ++ closure ⊦ Or p q) (d₁ ++ closure ⊦ r₁) (d₂ ++ closure ⊦ r₂)) refl e
        (cond agree))
    where
      contexts :
        (g ++ closure) ++ delete p (d₁ ++ closure) ++ delete q (d₂ ++ closure)
          ⊑ (g ++ delete p d₁ ++ delete q d₂) ++ closure
      contexts m with ∈-++⁻ (g ++ closure) m
      ... | inj₁ m′ with ∈-++⁻ g m′
      ...   | inj₁ mg = ∈-++⁺ˡ (∈-++⁺ˡ mg)
      ...   | inj₂ mc = ∈-++⁺ʳ (g ++ delete p d₁ ++ delete q d₂) mc
      contexts m | inj₂ m′ with ∈-++⁻ (delete p (d₁ ++ closure)) m′
      ... | inj₁ m₁ with ∈-++⁻ (delete p d₁) (delete-++ p d₁ closure m₁)
      ...   | inj₁ md = ∈-++⁺ˡ (∈-++⁺ʳ g (∈-++⁺ˡ md))
      ...   | inj₂ mc = ∈-++⁺ʳ (g ++ delete p d₁ ++ delete q d₂) mc
      contexts m | inj₂ m′ | inj₂ m₂ with ∈-++⁻ (delete q d₂) (delete-++ q d₂ closure m₂)
      ... | inj₁ md = ∈-++⁺ˡ (∈-++⁺ʳ g (∈-++⁺ʳ (delete p d₁) md))
      ... | inj₂ mc = ∈-++⁺ʳ (g ++ delete p d₁ ++ delete q d₂) mc
  logic (BotE p (g ⊦ Bot)) _ e refl = step-embeds by-outside (BotE p (g ++ closure ⊦ Bot)) refl e refl
  logic (AllI x (g ⊦ p)) _ e ok with else-just (any (mentions x) g) ok
  ... | none , refl =
    step-embeds by-outside (AllI x (g ++ closure ⊦ p)) refl e
      (cond′ (any-++ (mentions x) g closure none (closure-fresh x)))
  logic (AllE t (g ⊦ All q)) _ e refl = step-embeds by-outside (AllE t (g ++ closure ⊦ All q)) refl e refl
  logic (ExI q t (g ⊦ p)) _ e ok with then-just (does (p ≟ᶠ S.instantiate t q)) ok
  ... | agree , refl = step-embeds by-outside (ExI q t (g ++ closure ⊦ p)) refl e (cond agree)
  logic (ExE x (g ⊦ Ex q) (d ⊦ r)) _ e ok
    with else-just (mentions x q ∨ mentions x r ∨ any (mentions x) (delete (S.instantiate (var (free x)) q) d)) ok
  ... | none , refl with both-false (mentions x q) none
  ... | noneᵠ , others with both-false (mentions x r) others
  ... | noneʳ , noneᵈ =
    grow ((g ++ closure) ++ delete i (d ++ closure)) ((g ++ delete i d) ++ closure) r contexts
      (step-embeds by-outside (ExE x (g ++ closure ⊦ Ex q) (d ++ closure ⊦ r)) refl e (cond′ fresh′))
    where
      i = S.instantiate (var (free x)) q

      fresh′ : (mentions x q ∨ mentions x r ∨ any (mentions x) (delete i (d ++ closure))) ≡ false
      fresh′ rewrite noneᵠ | noneʳ =
        any-⊑ (mentions x) (delete i (d ++ closure)) (delete i d ++ closure) (delete-++ i d closure)
          (any-++ (mentions x) (delete i d) closure noneᵈ (closure-fresh x))

      contexts : (g ++ closure) ++ delete i (d ++ closure) ⊑ (g ++ delete i d) ++ closure
      contexts m with ∈-++⁻ (g ++ closure) m
      ... | inj₁ m′ with ∈-++⁻ g m′
      ...   | inj₁ mg = ∈-++⁺ˡ (∈-++⁺ˡ mg)
      ...   | inj₂ mc = ∈-++⁺ʳ (g ++ delete i d) mc
      contexts m | inj₂ m′ with ∈-++⁻ (delete i d) (delete-++ i d closure m′)
      ... | inj₁ md = ∈-++⁺ˡ (∈-++⁺ʳ g md)
      ... | inj₂ mc = ∈-++⁺ʳ (g ++ delete i d) mc
  logic (Refl t) _ _ refl = grow [] closure (Equal t t) (λ ()) (step-embeds by-outside (Refl t) refl tt refl)
  logic (Subst motive (g ⊦ Equal s t) (d ⊦ p)) _ e ok with then-just (does (p ≟ᶠ S.instantiate s motive)) ok
  ... | agree , refl =
    grow ((g ++ closure) ++ (d ++ closure)) ((g ++ d) ++ closure) (S.instantiate t motive) (joined g d)
      (step-embeds by-outside (Subst motive (g ++ closure ⊦ Equal s t) (d ++ closure ⊦ p)) refl e (cond agree))
  logic (PairInj1 (g ⊦ Equal (a ∙ b) (c ∙ f))) _ e refl =
    step-embeds by-outside (PairInj1 (g ++ closure ⊦ Equal (a ∙ b) (c ∙ f))) refl e refl
  logic (PairInj2 (g ⊦ Equal (a ∙ b) (c ∙ f))) _ e refl =
    step-embeds by-outside (PairInj2 (g ++ closure ⊦ Equal (a ∙ b) (c ∙ f))) refl e refl
  logic (Clash (g ⊦ Equal s t)) _ e ok with then-just (clashing s t) ok
  ... | differ , refl = step-embeds by-outside (Clash (g ++ closure ⊦ Equal s t)) refl e (cond differ)
  logic (EqDec s t) _ _ refl =
    grow [] closure (Or (Equal s t) (Imp (Equal s t) Bot)) (λ ())
      (step-embeds by-outside (EqDec s t) refl tt refl)
  logic (Induct motive (g ⊦ atomCase) (d ⊦ pairCase)) _ e ok
    with then-just (does (atomCase ≟ᶠ All (Imp S.notPair motive)) ∧ does (pairCase ≟ᶠ forPairs motive)) ok
  ... | agree , refl =
    grow ((g ++ closure) ++ (d ++ closure)) ((g ++ d) ++ closure) (All motive) (joined g d)
      (step-embeds by-outside (Induct motive (g ++ closure ⊦ atomCase) (d ++ closure ⊦ pairCase)) refl e
        (cond agree))
  logic (Cited n s) _ e refl = e

  step-embedsᴸ :
    ∀ r {s} → allowedᴸ (forget r) ≡ true → admitsᴸ r ≡ true → Premises E r → step r ≡ just s → E s
  step-embedsᴸ (Fold p args (g ⊦ q)) a _ e ok
    with then-just (does (length args ≟ᴺ arity p) ∧ does (q ≟ᶠ unfold p args)) ok
  ... | passed , refl with both-true (does (length args ≟ᴺ arity p)) passed
  ... | sameˡ , sameᵖ with is (q ≟ᶠ unfold p args) sameᵖ
  ... | refl = fold-step p args a (is (length args ≟ᴺ arity p) sameˡ) e
  step-embedsᴸ (Unfold (g ⊦ Atomic p args)) _ ad e ok with then-just (does (length args ≟ᴺ arity p)) ok
  ... | passed , refl = unfold-step p args (is (length args ≟ᴺ arity p) passed) ad e
  step-embedsᴸ (Unfold (g ⊦ Equal _ _)) _ _ _ ()
  step-embedsᴸ (Unfold (g ⊦ Bot)) _ _ _ ()
  step-embedsᴸ (Unfold (g ⊦ And _ _)) _ _ _ ()
  step-embedsᴸ (Unfold (g ⊦ Or _ _)) _ _ _ ()
  step-embedsᴸ (Unfold (g ⊦ Imp _ _)) _ _ _ ()
  step-embedsᴸ (Unfold (g ⊦ All _)) _ _ _ ()
  step-embedsᴸ (Unfold (g ⊦ Ex _)) _ _ _ ()
  step-embedsᴸ (EvalRun budget r code) _ _ _ ok with eval budget r code in ran
  step-embedsᴸ (EvalRun budget r code) _ _ _ refl | just (v , depth) =
    𝟘 , small-fin 0 , 0 , λ η → fact (here refl) (run-fact η {budget} {r} {code} {v} {depth} ran)
  step-embedsᴸ (Assume p) _ _ e ok = logic (Assume p) refl e ok
  step-embedsᴸ (ImpI p a) _ _ e ok = logic (ImpI p a) refl e ok
  step-embedsᴸ (ImpE a b) _ _ e ok = logic (ImpE a b) refl e ok
  step-embedsᴸ (AndI a b) _ _ e ok = logic (AndI a b) refl e ok
  step-embedsᴸ (AndE1 a) _ _ e ok = logic (AndE1 a) refl e ok
  step-embedsᴸ (AndE2 a) _ _ e ok = logic (AndE2 a) refl e ok
  step-embedsᴸ (OrI1 a q) _ _ e ok = logic (OrI1 a q) refl e ok
  step-embedsᴸ (OrI2 p a) _ _ e ok = logic (OrI2 p a) refl e ok
  step-embedsᴸ (OrE a b c) _ _ e ok = logic (OrE a b c) refl e ok
  step-embedsᴸ (BotE p a) _ _ e ok = logic (BotE p a) refl e ok
  step-embedsᴸ (AllI x a) _ _ e ok = logic (AllI x a) refl e ok
  step-embedsᴸ (AllE t a) _ _ e ok = logic (AllE t a) refl e ok
  step-embedsᴸ (ExI q t a) _ _ e ok = logic (ExI q t a) refl e ok
  step-embedsᴸ (ExE x a b) _ _ e ok = logic (ExE x a b) refl e ok
  step-embedsᴸ (Refl t) _ _ e ok = logic (Refl t) refl e ok
  step-embedsᴸ (Subst m a b) _ _ e ok = logic (Subst m a b) refl e ok
  step-embedsᴸ (PairInj1 a) _ _ e ok = logic (PairInj1 a) refl e ok
  step-embedsᴸ (PairInj2 a) _ _ e ok = logic (PairInj2 a) refl e ok
  step-embedsᴸ (Clash a) _ _ e ok = logic (Clash a) refl e ok
  step-embedsᴸ (EqDec s t) _ _ e ok = logic (EqDec s t) refl e ok
  step-embedsᴸ (Induct m a b) _ _ e ok = logic (Induct m a b) refl e ok
  step-embedsᴸ (Cited n a) _ _ e ok = logic (Cited n a) refl e ok

-- The test, as `uses` of the rules allowed, each unfolding of a type
-- predicate of level 0 at a rigid first argument.
open LevelUsing allowedᴸ admitsᴸ public using () renaming (uses to level-zero)

private
  module Embedded = LevelUsing.Checked allowedᴸ admitsᴸ E step-embedsᴸ

-- What a proof of level 0 proves has, for every choice of trees, a
-- derivation beside the negated closure, below ω² with cuts below a rank;
-- and then one with no cut, below ε₀.

embedding-level-zero :
  ∀ π {g p} → level-zero π ≡ true → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-outside ⊢[ h ∣ ρ ] close η p ∷ negs η (g ++ closure))
embedding-level-zero π used accepted = Embedded.checked π used accepted

cut-free-level-zero :
  ∀ π {g p} → level-zero π ≡ true → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-outside ⊢[ tower ρ h ∣ 0 ] close η p ∷ negs η (g ++ closure))
cut-free-level-zero π used accepted with embedding-level-zero π used accepted
... | h , small , ρ , d = h , small , ρ , λ η → cut-free (d η)
