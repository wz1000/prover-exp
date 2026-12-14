{-# OPTIONS --safe #-}

-- The logic of trees with evaluation: what cut elimination says of it.
--
-- The fragment is that of `theories/Base/Reflection/firstorder.px` with evaluation:
-- every rule, with a predicate folded only when it is evaluation. An atom
-- with as many arguments as its predicate is decided: one of evaluation
-- by evaluating, and one of the type predicates is false; the others are
-- left open. The calculus with these decided embeds the fragment as it
-- did the first-order one: evaluation folded or unfolded at closed
-- arguments is either true, and then has a derivation of the height of
-- its rank, or false, and then is left out, or cut against its negation,
-- which is true; unfolding a type predicate leaves out a false atom; and
-- running a program gives an atom that is true. So the fragment is
-- consistent by cut elimination alone, and it proves transfinite
-- induction, for an atom of one argument, along no order as long as ε₀.
module Shared.Reflection.WithEvaluation where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s) renaming (_<_ to _<ⁿ_; _≤_ to _≤ⁿ_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; 𝟘; 𝟙; ω²; _⊕_; fin; ≤-<; ≤⊕; ⊕≤; <⊕𝟙; ω^⟨_⟩; ω^-sum; fin-mono)
open import Shared.Ordinals.Cantor as Cantor using (fin<ω; ω<ω²; <-trans)
open import Shared.ProofTheory.Closing as Closing
open import Shared.ProofTheory.CutElimination as CutElimination using (tower; cut-free)
open import Shared.Evaluation.Decision as Decision using (evaluates?)
open import Shared.Kernel.Definition as Definition using (arity; unfold; place; fold1; disjunct; evaluation)
open import Shared.ProofTheory.Embedding as Embedding using (negs; Embeds; step-embeds)
open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; eval-sound)
import Shared.Evaluation.Evaluates as Evaluates
open import Shared.Evaluation.Evaluator as Evaluator using (eval)
open import Shared.Reflection.FirstOrder as FirstOrder using (allowed)
open import Base.Programs.Passed as Passed
import Shared.Semantics.Semantics as Semantics
open Semantics Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) using (⟦_⟧; embed-sem)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Rules as Rules using (withMP; markovNil)
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Pred; Evaluates; SameType; SameMember; bound; free; numeral)
open S.Tree
open S.Tm
open S.Fm
open import Shared.ProofTheory.Tait as Tait
open import Shared.ProofTheory.Truth as Truth using (Decided; ruled; ruled-subst; ruled-pair; module Model)
open import Base.Ordinals.UpperBound as UpperBound
open Reading

private
  variable
    T : Atoms
    Γ : Seq
    ρ : ℕ

-- What holds in a reading whose falsities are decided by the calculus has
-- a derivation with no cut, of the height of its rank.

module _
  {T : Atoms} {ι : Reading}
  (fictions : ∀ {p ts} → pos-false ι p ts → Fiction T p ts)
  (facts : ∀ {p ts} → neg-false ι p ts → Fact T p ts)
  where

  private
    in-part : ∀ {a b} → suc a <ⁿ suc (suc (a ⊔ b))
    in-part {a} {b} = s≤s (s≤s (ℕₚ.m≤m⊔n a b))

    in-part′ : ∀ {a b} → suc b <ⁿ suc (suc (a ⊔ b))
    in-part′ {a} {b} = s≤s (s≤s (ℕₚ.m≤n⊔m a b))

    in-instance : ∀ (A : Form 1) t → fin (suc (rank (A [ t ]))) < fin (suc (suc (rank A)))
    in-instance A t = fin-mono (s≤s (s≤s (ℕₚ.≤-reflexive (rank-sub (t ▸) A))))

    dual-instance : ∀ (A : Form 1) t {Δ} → ~ (A [ t ]) ∷ Δ ⊆ (~ A) [ t ] ∷ Δ
    dual-instance A t (here e) = here (trans e (sym (~-sub (t ▸) A)))
    dual-instance A t (there m) = there m

  derivable : ∀ {B} → Refutes ι B → T ⊢[ fin (suc (rank B)) ∣ ρ ] ~ B ∷ Γ
  derivable (unequal d) = apart d (here refl)
  derivable equal = same (here refl)
  derivable (atom⁺ x) = fiction (here refl) (fictions x)
  derivable (atom⁻ x) = fact (here refl) (facts x)
  derivable (andˡ r) = left (here refl) (fin-mono in-part) (derivable r)
  derivable (andʳ r) = right (here refl) (fin-mono in-part′) (derivable r)
  derivable (or-both r r′) = both (here refl) (fin-mono in-part) (derivable r) (fin-mono in-part′) (derivable r′)
  derivable (all-at {A} t r) = some (here refl) t (in-instance A t) (weaken (dual-instance A t) (derivable r))
  derivable (ex-every {A} f) =
    every (here refl) (λ t → fin (suc (rank (A [ t ])))) (in-instance A) λ t →
      weaken (dual-instance A t) (derivable (f t))

  held : ∀ {A} → Holds-in ι A → T ⊢[ fin (suc (rank A)) ∣ ρ ] A ∷ Γ
  held {A = A} r = subst₂ (λ k C → _ ⊢[ fin (suc k) ∣ _ ] C ∷ _) (rank-~ A) (~~ A) (derivable r)

-- The model: evaluation as the relation it is, the type predicates
-- holding of nothing. An atom is decided when it has as many arguments as
-- its predicate.

proper : Decided
proper p n = does (n ≟ᴺ arity p)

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

module Std = Model Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) proper (λ p vs _ → tell p vs)

open Std using (Sought; told; ex; or′; Told; plain′; no-pair; and′; env)

-- The atoms so decided: those that hold are facts, those that do not,
-- fictions.
by-evaluation : Atoms
by-evaluation = record
  { Fact = neg-false Std.model
  ; Fiction = pos-false Std.model
  ; never-both = λ (_ , h) (_ , n) → n h
  }

-- A predicate's atoms of one argument are left open.
unary : ∀ p → proper p 1 ≡ false
unary Evaluates = refl
unary (SameType _) = refl
unary (SameMember _) = refl

-- So the model is a base for the boundedness theorem, which the calculus
-- agrees with.

std : ∀ p₀ → Base p₀
std p₀ = Std.model-base p₀ (unary p₀)

private
  shut : ∀ p₀ → proper p₀ 1 ≡ true → ⊥
  shut p₀ d with trans (sym d) (unary p₀)
  ... | ()

agreed : ∀ p₀ → Agrees by-evaluation p₀ (base (std p₀))
agreed p₀ = record
  { facts = λ (_ , n) (_ , h) → n h
  ; fictions = λ (_ , h) (_ , n) → n h
  ; open⁺ = λ (d , _) → shut p₀ d
  ; open⁻ = λ (d , _) → shut p₀ d
  }

-- Evaluation unfolded, at any arguments: the existentials and
-- disjunctions of what can be told.

private
  plainly : ∀ {n} {p : Fm n} → Truth.plain proper p ≡ true → Sought p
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

  four : ∀ (args : List (Tm 0)) → length args ≡ 4 → proper Evaluates (length args) ≡ true
  four args l rewrite l = refl

  ruled-unfold : ∀ args → ruled proper (unfold Evaluates args) ≡ true
  ruled-unfold args = ruled-subst proper (place args) (fold1 Or (map disjunct evaluation))

  -- An atom of evaluation at closed arguments: a fact when it holds, a
  -- fiction when it does not.

  fact-of : ∀ η args → length args ≡ 4 → ⟦ Atomic Evaluates args ⟧ (env η)
    → Fact by-evaluation Evaluates (terms ⟪ η ⟫ args)
  fact-of η args l h with Std.true-is-held η (Atomic Evaluates args) (four args l) h
  ... | atom⁻ x = x

  fiction-of : ∀ η args → length args ≡ 4 → ¬ ⟦ Atomic Evaluates args ⟧ (env η)
    → Fiction by-evaluation Evaluates (terms ⟪ η ⟫ args)
  fiction-of η args l n with Std.false-refuted (Atomic Evaluates args) (four args l) (Std.agrees η) n
  ... | atom⁺ x = x

  -- And its unfolding: holding when it holds, refuted when it does not.

  unfold-held : ∀ η args → length args ≡ 4 → ⟦ Atomic Evaluates args ⟧ (env η)
    → Holds-in Std.model (close η (unfold Evaluates args))
  unfold-held η args l h =
    Std.true-is-held η (unfold Evaluates args) (ruled-unfold args) (proj₂ (Fixed.unfolds args l (env η)) h)

  unfold-refuted : ∀ η args → length args ≡ 4 → ¬ ⟦ Atomic Evaluates args ⟧ (env η)
    → Refutes Std.model (close η (unfold Evaluates args))
  unfold-refuted η args l n =
    Std.sought-refuted (sought args) (Std.agrees η) λ u → n (proj₁ (Fixed.unfolds args l (env η)) u)

  holding :
    ∀ {Δ k} η p → Holds-in Std.model (close η p) → by-evaluation ⊢[ fin (suc (depth p)) ∣ k ] close η p ∷ Δ
  holding {Γ} {ρ} η p r =
    subst (λ k → by-evaluation ⊢[ fin (suc k) ∣ ρ ] close η p ∷ Γ) (rank-form ⟪ η ⟫ p)
      (held (λ x → x) (λ x → x) r)

  refuting :
    ∀ {Δ k} η p → Refutes Std.model (close η p) → by-evaluation ⊢[ fin (suc (depth p)) ∣ k ] ~ close η p ∷ Δ
  refuting {Γ} {ρ} η p r =
    subst (λ k → by-evaluation ⊢[ fin (suc k) ∣ ρ ] ~ close η p ∷ Γ) (rank-form ⟪ η ⟫ p)
      (derivable (λ x → x) (λ x → x) r)

-- The proofs of the fragment as derivations in the calculus that decides
-- the atoms so.

private
  E : Sequent → Set
  E = Embeds by-evaluation

  small : ∀ {α β} → α < ω² → β < ω² → α ⊕ β < ω²
  small = ω^-sum

  small-fin : ∀ k → fin k < ω²
  small-fin k = <-trans (fin<ω k) ω<ω²

  firstˢ : ∀ α β → α < α ⊕ β ⊕ 𝟙
  firstˢ α β = ≤-< (≤⊕ α β) (<⊕𝟙 (α ⊕ β))

  secondˢ : ∀ α β → β < α ⊕ β ⊕ 𝟙
  secondˢ α β = ≤-< (⊕≤ α β) (<⊕𝟙 (α ⊕ β))

  unfolding-evaluation : ∀ {g} args → length args ≡ 4 → E (g ⊦ Atomic Evaluates args) → E (g ⊦ unfold Evaluates args)
  unfolding-evaluation {g} args l (h , sh , ρ , d) = h ⊕ H , small sh (small-fin _) , ρ , by-cases
    where
      H = fin (suc (depth (unfold Evaluates args)))

      by-cases : ∀ η → by-evaluation ⊢[ h ⊕ H ∣ ρ ] close η (unfold Evaluates args) ∷ negs η g
      by-cases η with Std.decide-plain (Atomic Evaluates args) (four args l) (env η)
      ... | yes t = raise (⊕≤ h H) (holding η (unfold Evaluates args) (unfold-held η args l t))
      ... | no f = raise (≤⊕ h H) (weaken there (drop (pos (fiction-of η args l f)) (λ m → m) (d η)))

  -- An atom that is a fiction for every choice of trees unfolds to
  -- anything.
  unfolding-void :
    ∀ {g} p args q → (∀ η → Fiction by-evaluation p (terms ⟪ η ⟫ args)) → E (g ⊦ Atomic p args) → E (g ⊦ q)
  unfolding-void p args q f (h , sh , ρ , d) = h , sh , ρ , λ η → weaken there (drop (pos (f η)) (λ m → m) (d η))

  unfold-step : ∀ {g} p args → length args ≡ arity p → E (g ⊦ Atomic p args) → E (g ⊦ unfold p args)
  unfold-step Evaluates args l e = unfolding-evaluation args l e
  unfold-step (SameType l) (a ∷ b ∷ []) _ e =
    unfolding-void (SameType l) (a ∷ b ∷ []) (unfold (SameType l) (a ∷ b ∷ [])) (λ η → refl , λ ()) e
  unfold-step (SameType _) [] () _
  unfold-step (SameType _) (_ ∷ []) () _
  unfold-step (SameType _) (_ ∷ _ ∷ _ ∷ _) () _
  unfold-step (SameMember l) (a ∷ b ∷ c ∷ []) _ e =
    unfolding-void (SameMember l) (a ∷ b ∷ c ∷ []) (unfold (SameMember l) (a ∷ b ∷ c ∷ [])) (λ η → refl , λ ()) e
  unfold-step (SameMember _) [] () _
  unfold-step (SameMember _) (_ ∷ []) () _
  unfold-step (SameMember _) (_ ∷ _ ∷ []) () _
  unfold-step (SameMember _) (_ ∷ _ ∷ _ ∷ _ ∷ _) () _

  folding : ∀ {g} args → length args ≡ 4 → E (g ⊦ unfold Evaluates args) → E (g ⊦ Atomic Evaluates args)
  folding {g} args l (h , sh , ρ , d) =
    h ⊕ H ⊕ 𝟙 , small (small sh (small-fin _)) (small-fin 1) , ρ ⊔ suc D , by-cases
    where
      D = depth (unfold Evaluates args)
      H = fin (suc D)

      by-cases : ∀ η → by-evaluation ⊢[ h ⊕ H ⊕ 𝟙 ∣ ρ ⊔ suc D ] close η (Atomic Evaluates args) ∷ negs η g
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
    → Fact by-evaluation Evaluates (terms ⟪ η ⟫ (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []))
  run-fact η {budget} {r} {code} {v} {depth} ran =
    fact-of η (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []) refl evaluated
    where
      evaluated : ⟦ Atomic Evaluates (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []) ⟧ (env η)
      evaluated
        rewrite embed-sem (numeral depth) (env η) | embed-sem r (env η) | embed-sem code (env η) | embed-sem v (env η)
        = eval-sound budget r code ran

-- Every rule, a predicate folded only when it is evaluation.
allowedₑ : Rule ⊤ → Bool
allowedₑ (Fold Evaluates _ _) = true
allowedₑ (Fold _ _ _) = false
allowedₑ _ = true

private
  step-embedsₑ : ∀ r {s} → allowedₑ (forget r) ≡ true → Premises E r → step r ≡ just s → E s
  step-embedsₑ (Fold Evaluates args (g ⊦ p)) _ e ok
    with then-just (does (length args ≟ᴺ arity Evaluates) ∧ does (p ≟ᶠ unfold Evaluates args)) ok
  ... | passed , refl with both-true (does (length args ≟ᴺ arity Evaluates)) passed
  ... | sameˡ , sameᵖ with is (p ≟ᶠ unfold Evaluates args) sameᵖ
  ... | refl = folding args (is (length args ≟ᴺ arity Evaluates) sameˡ) e
  step-embedsₑ (Fold (SameType _) _ _) () _ _
  step-embedsₑ (Fold (SameMember _) _ _) () _ _
  step-embedsₑ (Unfold (g ⊦ Atomic predicate args)) _ e ok
    with then-just (does (length args ≟ᴺ arity predicate)) ok
  ... | passed , refl = unfold-step predicate args (is (length args ≟ᴺ arity predicate) passed) e
  step-embedsₑ (Unfold (g ⊦ Equal _ _)) _ _ ()
  step-embedsₑ (Unfold (g ⊦ Bot)) _ _ ()
  step-embedsₑ (Unfold (g ⊦ And _ _)) _ _ ()
  step-embedsₑ (Unfold (g ⊦ Or _ _)) _ _ ()
  step-embedsₑ (Unfold (g ⊦ Imp _ _)) _ _ ()
  step-embedsₑ (Unfold (g ⊦ All _)) _ _ ()
  step-embedsₑ (Unfold (g ⊦ Ex _)) _ _ ()
  step-embedsₑ (EvalRun budget r code) _ _ ok with eval budget r code in ran
  step-embedsₑ (EvalRun budget r code) _ _ refl | just (v , depth) =
    𝟘 , small-fin 0 , 0 , λ η → fact (here refl) (run-fact η {budget} {r} {code} {v} {depth} ran)
  step-embedsₑ (Assume p) _ e ok = step-embeds by-evaluation (Assume p) refl e ok
  step-embedsₑ (ImpI p a) _ e ok = step-embeds by-evaluation (ImpI p a) refl e ok
  step-embedsₑ (ImpE a b) _ e ok = step-embeds by-evaluation (ImpE a b) refl e ok
  step-embedsₑ (AndI a b) _ e ok = step-embeds by-evaluation (AndI a b) refl e ok
  step-embedsₑ (AndE1 a) _ e ok = step-embeds by-evaluation (AndE1 a) refl e ok
  step-embedsₑ (AndE2 a) _ e ok = step-embeds by-evaluation (AndE2 a) refl e ok
  step-embedsₑ (OrI1 a q) _ e ok = step-embeds by-evaluation (OrI1 a q) refl e ok
  step-embedsₑ (OrI2 p a) _ e ok = step-embeds by-evaluation (OrI2 p a) refl e ok
  step-embedsₑ (OrE a b c) _ e ok = step-embeds by-evaluation (OrE a b c) refl e ok
  step-embedsₑ (BotE p a) _ e ok = step-embeds by-evaluation (BotE p a) refl e ok
  step-embedsₑ (AllI x a) _ e ok = step-embeds by-evaluation (AllI x a) refl e ok
  step-embedsₑ (AllE t a) _ e ok = step-embeds by-evaluation (AllE t a) refl e ok
  step-embedsₑ (ExI q t a) _ e ok = step-embeds by-evaluation (ExI q t a) refl e ok
  step-embedsₑ (ExE x a b) _ e ok = step-embeds by-evaluation (ExE x a b) refl e ok
  step-embedsₑ (Refl t) _ e ok = step-embeds by-evaluation (Refl t) refl e ok
  step-embedsₑ (Subst m a b) _ e ok = step-embeds by-evaluation (Subst m a b) refl e ok
  step-embedsₑ (PairInj1 a) _ e ok = step-embeds by-evaluation (PairInj1 a) refl e ok
  step-embedsₑ (PairInj2 a) _ e ok = step-embeds by-evaluation (PairInj2 a) refl e ok
  step-embedsₑ (Clash a) _ e ok = step-embeds by-evaluation (Clash a) refl e ok
  step-embedsₑ (EqDec s t) _ e ok = step-embeds by-evaluation (EqDec s t) refl e ok
  step-embedsₑ (Induct m a b) _ e ok = step-embeds by-evaluation (Induct m a b) refl e ok
  step-embedsₑ (Cited n a) _ e ok = step-embeds by-evaluation (Cited n a) refl e ok

-- The test, as `withEvaluation` in `self/firstorder.px`.
open Using allowedₑ (λ _ → ⊤) (λ _ _ _ _ → tt) public using () renaming (uses to with-evaluation)

module WithMarkov (leaf : E ([] ⊦ markovNil)) =
  UsingFor withMP allowedₑ E step-embedsₑ (λ _ → leaf)

private
  open Using allowedₑ E step-embedsₑ using (uses; within; checked)
  open Using allowedₑ (λ _ → ⊤) (λ _ _ _ _ → tt) using () renaming (within to within′)

  mutual
    agree : ∀ π → with-evaluation π ≡ uses π
    agree (proof r) = cong (allowedₑ (forget r) ∧_) (agree-within r)

    agree-within : ∀ r → within′ r ≡ within r
    agree-within (Assume p) = refl
    agree-within (ImpI p a) = agree a
    agree-within (ImpE a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (AndI a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (AndE1 a) = agree a
    agree-within (AndE2 a) = agree a
    agree-within (OrI1 a q) = agree a
    agree-within (OrI2 p a) = agree a
    agree-within (OrE a b c) = cong₂ _∧_ (agree a) (cong₂ _∧_ (agree b) (agree c))
    agree-within (BotE p a) = agree a
    agree-within (AllI x a) = agree a
    agree-within (AllE t a) = agree a
    agree-within (ExI q t a) = agree a
    agree-within (ExE x a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (Refl t) = refl
    agree-within (Subst motive a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (PairInj1 a) = agree a
    agree-within (PairInj2 a) = agree a
    agree-within (Clash a) = agree a
    agree-within (EqDec s t) = refl
    agree-within (Induct motive a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (Fold predicate args a) = agree a
    agree-within (Unfold a) = agree a
    agree-within (EvalRun budget env code) = refl
    agree-within (Cited name a) = agree a

-- What a proof of the fragment proves has, for every choice of trees, a
-- derivation in that calculus, below ω² and with cuts below a rank, both
-- depending on the proof alone; and then one with no cut, below ε₀.

embedding-with-evaluation :
  ∀ π {g p} → with-evaluation π ≡ true → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-evaluation ⊢[ h ∣ ρ ] close η p ∷ negs η g)
embedding-with-evaluation π used accepted = checked π (trans (sym (agree π)) used) accepted

cut-free-with-evaluation :
  ∀ π {g p} → with-evaluation π ≡ true → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-evaluation ⊢[ tower ρ h ∣ 0 ] close η p ∷ negs η g)
cut-free-with-evaluation π used accepted with embedding-with-evaluation π used accepted
... | h , small , ρ , d = h , small , ρ , λ η → cut-free (d η)

-- The fragment proves no falsity, by cut elimination and nothing else.
consistent-with-evaluation : ∀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
consistent-with-evaluation π used accepted with cut-free-with-evaluation π used accepted
... | _ , _ , _ , d = no-falsity (d (λ _ → atom "Nil"))

-- If it proves transfinite induction for p₀ along the order a formula
-- defines, then for an ordinal α below ε₀ that the proof gives, no tree
-- has rank ω^α or more in that order, read in the model.
ti-bounded-with-evaluation :
  ∀ Prec p₀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → Σ[ α ∈ O ] ∀ η s → ¬ Bounded.Out p₀ (std p₀) (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
ti-bounded-with-evaluation Prec p₀ π used accepted with cut-free-with-evaluation π used accepted
... | h , _ , ρ , d = tower ρ h , λ η → along-bounded η Prec p₀ (std p₀) (agreed p₀) (d η) λ ()

-- So it proves it along no order into which the ordinals below ε₀ can be
-- laid in order there.
not-along-ε₀-with-evaluation :
  ∀ Prec p₀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds-in Std.model (close η (Prec ⟨ f β , f γ ⟩)))
not-along-ε₀-with-evaluation Prec p₀ π used accepted η with ti-bounded-with-evaluation Prec p₀ π used accepted
... | α , limit = no-climb η Prec p₀ (std p₀) α (limit η)

-- With the order read as true, when it is ruled: its atoms decided and
-- what each implication assumes plain.
not-along-ε₀-true-with-evaluation :
  ∀ Prec p₀ → ruled proper Prec ≡ true → ∀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (env η))
not-along-ε₀-true-with-evaluation Prec p₀ rp π used accepted η f up =
  not-along-ε₀-with-evaluation Prec p₀ π used accepted η f λ {β} {γ} p →
    Std.true-is-held η (Prec ⟨ f β , f γ ⟩) (ruled-pair proper Prec rp (f β) (f γ)) (up p)
