{-# OPTIONS --safe #-}

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Level using (0ℓ)

-- The whole logic, read classically.
--
-- With excluded middle, every atom with as many arguments as its
-- predicate is decided by the model of `Model`: the type predicates of
-- every level as well as evaluation. The calculus that decides those
-- atoms then embeds every proof, as `WithEvaluation` embeds those with
-- evaluation: an atom folded or unfolded is either true, and what it
-- unfolds to is true and has a derivation of the height of its rank, or
-- false, and then the atom is left out, or cut against the negation of
-- what it unfolds to, which is true. The heights stay below ω² and the
-- cuts below a rank the proof gives, so cut elimination ends below ε₀.
--
-- The clauses of the predicates do not mention an atom of one argument,
-- so the boundedness theorem applies as it is: the whole logic proves
-- transfinite induction for such an atom along no order as long as ε₀.
-- Measured so, the type predicates add nothing to the strength of the
-- logic. Excluded middle is needed to decide them: whether a tree is a
-- type is not decidable, and refuting a false clause asks for a member
-- of a domain at which a family fails.
module Base.Levels.LevelDecided (em : ExcludedMiddle 0ℓ) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Integer using (+_; -[1+_])
open import Data.List using (List; []; _∷_; _++_; length; map; foldr; applyUpTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s) renaming (_<_ to _<ⁿ_; _≤_ to _≤ⁿ_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no; ¬_; does)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; 𝟘; 𝟙; ω²; _⊕_; fin; ≤-<; ≤⊕; ⊕≤; <⊕𝟙; ω^⟨_⟩; ω^-sum; fin-mono)
open import Shared.Ordinals.Cantor as Cantor using (fin<ω; ω<ω²; <-trans)
open import Shared.ProofTheory.Closing as Closing
open import Base.Consistency.Consistency as Consistency using (unfolds)
open import Shared.ProofTheory.CutElimination as CutElimination using (tower; cut-free)
import Shared.Kernel.Definition as D
open D using (arity; unfold; Clause; disjunct; fold1; equations)
open import Shared.ProofTheory.Embedding as Embedding using (negs; Embeds; step-embeds)
open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; eval-sound)
open import Shared.Kernel.Names as Names using (named)
open import Shared.Evaluation.Evaluator as Evaluator using (eval)
open import Shared.Semantics.Model as Model using (Typeᴹ; Memberᴹ; ⟦_⟧; ⟦_⟧ᵗ; ⟦_⟧ˢ; holds; _▹_; embed-sem)
open import Base.Programs.Passed as Passed
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Rules as Rules using (Logic; withoutMP; withMP; markovNil)
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Var; Pred; Evaluates; SameType; SameMember; bound; free; numeral)
open S.Tree
open S.Tm
open S.Fm
open import Shared.ProofTheory.Tait as Tait
import Shared.ProofTheory.Truth as Truth
open Truth using (Decided; unlift; unlift-lift; length-subs)
open import Base.Ordinals.UpperBound as UpperBound
open Reading

private
  variable
    n : ℕ
    Γ : Seq
    ρ : ℕ

-- An atom is decided when it has as many arguments as its predicate.
proper : Decided
proper p k = does (k ≟ᴺ arity p)

module Std = Truth.Model Evalᵣ Typeᴹ Memberᴹ proper (λ _ _ _ → em)

open Std using (model; _≈_; env; agrees)

-- Those that hold are facts, those that do not, fictions.
by-model : Atoms
by-model = record
  { Fact = neg-false model
  ; Fiction = pos-false model
  ; never-both = λ (_ , h) (_ , n) → n h
  }

-- Every atom of a formula has as many arguments as its predicate.
whole : Fm n → Bool
whole (Equal _ _) = true
whole (Atomic p ts) = proper p (length ts)
whole Bot = true
whole (And p q) = whole p ∧ whole q
whole (Or p q) = whole p ∧ whole q
whole (Imp p q) = whole p ∧ whole q
whole (All p) = whole p
whole (Ex p) = whole p

whole-subst : ∀ {a b} (σ : Var a → Tm b) (p : Fm a) → whole (S.subst σ p) ≡ whole p
whole-subst σ (Equal _ _) = refl
whole-subst σ (Atomic p ts) = cong (proper p) (length-subs σ ts)
whole-subst σ Bot = refl
whole-subst σ (And p q) = cong₂ _∧_ (whole-subst σ p) (whole-subst σ q)
whole-subst σ (Or p q) = cong₂ _∧_ (whole-subst σ p) (whole-subst σ q)
whole-subst σ (Imp p q) = cong₂ _∧_ (whole-subst σ p) (whole-subst σ q)
whole-subst σ (All p) = whole-subst (S.under σ) p
whole-subst σ (Ex p) = whole-subst (S.under σ) p

private
  ∧-intro : ∀ {b c} → b ≡ true → c ≡ true → b ∧ c ≡ true
  ∧-intro p q rewrite p = q

  wholes : List (Fm 0) → Bool
  wholes [] = true
  wholes (p ∷ ps) = whole p ∧ wholes ps

  wholes-++ : ∀ ps qs → wholes ps ≡ true → wholes qs ≡ true → wholes (ps ++ qs) ≡ true
  wholes-++ [] qs _ w = w
  wholes-++ (p ∷ ps) qs w w′ =
    ∧-intro (proj₁ (both-true (whole p) w)) (wholes-++ ps qs (proj₂ (both-true (whole p) w)) w′)

  wholes-equations : ∀ i ts → wholes (equations i ts) ≡ true
  wholes-equations i [] = refl
  wholes-equations i (t ∷ ts) = wholes-equations (suc i) ts

  whole-and : ∀ ps → wholes ps ≡ true → whole (fold1 And ps) ≡ true
  whole-and [] _ = refl
  whole-and (p ∷ []) w = proj₁ (both-true (whole p) w)
  whole-and (p ∷ q ∷ ps) w =
    ∧-intro (proj₁ (both-true (whole p) w)) (whole-and (q ∷ ps) (proj₂ (both-true (whole p) w)))

  whole-closed : ∀ xs F → whole (foldr D.close F xs) ≡ whole F
  whole-closed [] F = refl
  whole-closed (x ∷ xs) F =
    trans (whole-subst (S.binding (named x)) (foldr D.close F xs)) (whole-closed xs F)

  whole-disjunct : ∀ c → wholes (D.premises c) ≡ true → whole (disjunct c) ≡ true
  whole-disjunct c w =
    trans (whole-closed (D.vars c) _)
      (whole-and (equations 0 (D.args c) ++ D.premises c)
        (wholes-++ (equations 0 (D.args c)) (D.premises c) (wholes-equations 0 (D.args c)) w))

  every-clause : List Clause → Bool
  every-clause [] = true
  every-clause (c ∷ cs) = wholes (D.premises c) ∧ every-clause cs

  every-++ : ∀ cs ds → every-clause cs ≡ true → every-clause ds ≡ true → every-clause (cs ++ ds) ≡ true
  every-++ [] ds _ w = w
  every-++ (c ∷ cs) ds w w′ =
    ∧-intro (proj₁ (both-true (wholes (D.premises c)) w))
      (every-++ cs ds (proj₂ (both-true (wholes (D.premises c)) w)) w′)

  every-up-to :
    ∀ k (f : ℕ → Clause) → (∀ i → wholes (D.premises (f i)) ≡ true) → every-clause (applyUpTo f k) ≡ true
  every-up-to zero f w = refl
  every-up-to (suc k) f w = ∧-intro (w zero) (every-up-to k (λ i → f (suc i)) (λ i → w (suc i)))

  whole-or : ∀ cs → every-clause cs ≡ true → whole (fold1 Or (map disjunct cs)) ≡ true
  whole-or [] _ = refl
  whole-or (c ∷ []) w = whole-disjunct c (proj₁ (both-true (wholes (D.premises c)) w))
  whole-or (c ∷ d ∷ cs) w =
    ∧-intro (whole-disjunct c (proj₁ (both-true (wholes (D.premises c)) w)))
      (whole-or (d ∷ cs) (proj₂ (both-true (wholes (D.premises c)) w)))

  lower-types : ∀ l → every-clause (D.lowerTypes l) ≡ true
  lower-types (+ zero) = refl
  lower-types (+ suc _) = refl
  lower-types -[1+ _ ] = refl

  lower-members : ∀ l → every-clause (D.lowerMembers l) ≡ true
  lower-members (+ zero) = refl
  lower-members (+ suc _) = refl
  lower-members -[1+ _ ] = refl

  every-of : ∀ p → every-clause (D.clauses p) ≡ true
  every-of Evaluates = refl
  every-of (SameType l) =
    every-++ (D.typeFormers l) (applyUpTo D.universeType (D.below l) ++ D.lowerTypes l) refl
      (every-++ (applyUpTo D.universeType (D.below l)) (D.lowerTypes l)
        (every-up-to (D.below l) D.universeType λ _ → refl) (lower-types l))
  every-of (SameMember l) =
    every-++ (D.memberFormers l) (applyUpTo D.universeMember (D.below l) ++ D.lowerMembers l) refl
      (every-++ (applyUpTo D.universeMember (D.below l)) (D.lowerMembers l)
        (every-up-to (D.below l) D.universeMember λ _ → refl) (lower-members l))

-- What an atom unfolds to has only atoms the model decides.
whole-unfold : ∀ p args → whole (unfold p args) ≡ true
whole-unfold p args =
  trans (whole-subst (D.place args) (fold1 Or (map disjunct (D.clauses p)))) (whole-or (D.clauses p) (every-of p))

-- Excluded middle: what is true holds in the model's reading, and what is
-- not true is refuted in it.

private
  term-agrees : ∀ {κ : Val n 0} {η} → κ ≈ η → (t : Tm n) → termᵗ κ t ≡ lift (⟦ t ⟧ᵗ η)
  term-agrees e (atom s) = refl
  term-agrees e (l ∙ r) = cong₂ _∙_ (term-agrees e l) (term-agrees e r)
  term-agrees e (var v) = e v

  terms-agree : ∀ {κ : Val n 0} {η} → κ ≈ η → (ts : List (Tm n)) → map unlift (terms κ ts) ≡ ⟦ ts ⟧ˢ η
  terms-agree e [] = refl
  terms-agree e (t ∷ ts) =
    cong₂ _∷_ (trans (cong unlift (term-agrees e t)) (unlift-lift _)) (terms-agree e ts)

  length-terms : ∀ {κ : Val n 0} (ts : List (Tm n)) → length (terms κ ts) ≡ length ts
  length-terms [] = refl
  length-terms (t ∷ ts) = cong suc (length-terms ts)

  under-agrees : ∀ {κ : Val n 0} {η} → κ ≈ η → ∀ u → (λ v → sub (u ▸) (↑ κ v)) ≈ (η ▹ u)
  under-agrees e u (bound zero) = refl
  under-agrees e u (bound (suc i)) = ground (trans (cong wk (e (bound i))) (wk-lift _)) (u ▸)
  under-agrees e u (free x) = ground (trans (cong wk (e (free x))) (wk-lift _)) (u ▸)

  instance′ : ∀ (κ : Val n 0) (q : Fm (suc n)) u → form (↑ κ) q [ u ] ≡ form (λ v → sub (u ▸) (↑ κ v)) q
  instance′ κ q u = substᶠ-form (u ▸) (↑ κ) q

  instance~ :
    ∀ (κ : Val n 0) (q : Fm (suc n)) u → (~ form (↑ κ) q) [ u ] ≡ ~ form (λ v → sub (u ▸) (↑ κ v)) q
  instance~ κ q u = trans (~-sub (u ▸) (form (↑ κ) q)) (cong ~_ (instance′ κ q u))

mutual
  held-if-true :
    ∀ (p : Fm n) → whole p ≡ true → ∀ {η} {κ : Val n 0} → κ ≈ η → ⟦ p ⟧ η → Refutes model (~ form κ p)
  held-if-true (Equal s t) _ e h =
    subst (λ x → Refutes model (ne (termᵗ _ s) x))
      (trans (term-agrees e s) (trans (cong lift h) (sym (term-agrees e t)))) equal
  held-if-true (Atomic p ts) d e h =
    atom⁻ (trans (cong (proper p) (length-terms ts)) d , subst (holds p) (sym (terms-agree e ts)) h)
  held-if-true Bot _ e ()
  held-if-true (And p q) d e (a , b) with both-true (whole p) d
  ... | dp , dq = or-both (held-if-true p dp e a) (held-if-true q dq e b)
  held-if-true (Or p q) d e (inj₁ a) = andˡ (held-if-true p (proj₁ (both-true (whole p) d)) e a)
  held-if-true (Or p q) d e (inj₂ b) = andʳ (held-if-true q (proj₂ (both-true (whole p) d)) e b)
  held-if-true (Imp p q) d {η} {κ} e f with both-true (whole p) d | em {⟦ p ⟧ η}
  ... | _ , dq | yes a = andʳ (held-if-true q dq e (f a))
  ... | dp , _ | no na = andˡ (subst (Refutes model) (sym (~~ (form κ p))) (refuted-if-false p dp e na))
  held-if-true (All q) d {κ = κ} e f =
    ex-every λ u → subst (Refutes model) (sym (instance~ κ q u)) (held-if-true q d (under-agrees e u) (f u))
  held-if-true (Ex q) d {κ = κ} e (u , h) =
    all-at u (subst (Refutes model) (sym (instance~ κ q u)) (held-if-true q d (under-agrees e u) h))

  refuted-if-false :
    ∀ (p : Fm n) → whole p ≡ true → ∀ {η} {κ : Val n 0} → κ ≈ η → ¬ ⟦ p ⟧ η → Refutes model (form κ p)
  refuted-if-false (Equal s t) _ e n =
    unequal λ same → n (lift-injective (trans (sym (term-agrees e s)) (trans same (term-agrees e t))))
  refuted-if-false (Atomic p ts) d e n =
    atom⁺ (trans (cong (proper p) (length-terms ts)) d , λ h → n (subst (holds p) (terms-agree e ts) h))
  refuted-if-false Bot _ e n = equal
  refuted-if-false (And p q) d {η} e n with both-true (whole p) d | em {⟦ p ⟧ η}
  ... | _ , dq | yes a = andʳ (refuted-if-false q dq e λ b → n (a , b))
  ... | dp , _ | no na = andˡ (refuted-if-false p dp e na)
  refuted-if-false (Or p q) d e n with both-true (whole p) d
  ... | dp , dq =
    or-both (refuted-if-false p dp e λ a → n (inj₁ a)) (refuted-if-false q dq e λ b → n (inj₂ b))
  refuted-if-false (Imp p q) d {η} e n with both-true (whole p) d | em {⟦ p ⟧ η}
  ... | dp , dq | yes a = or-both (held-if-true p dp e a) (refuted-if-false q dq e λ b → n λ _ → b)
  ... | _ | no na = ⊥-elim (n λ a → ⊥-elim (na a))
  refuted-if-false (All q) d {η} {κ} e n with em {Σ[ u ∈ Tree ] ¬ ⟦ q ⟧ (η ▹ u)}
  ... | yes (u , nu) =
    all-at u (subst (Refutes model) (sym (instance′ κ q u)) (refuted-if-false q d (under-agrees e u) nu))
  ... | no none = ⊥-elim (n each)
    where
      each : ∀ u → ⟦ q ⟧ (η ▹ u)
      each u with em {⟦ q ⟧ (η ▹ u)}
      ... | yes h = h
      ... | no nh = ⊥-elim (none (u , nh))
  refuted-if-false (Ex q) d {κ = κ} e n =
    ex-every λ u →
      subst (Refutes model) (sym (instance′ κ q u)) (refuted-if-false q d (under-agrees e u) λ h → n (u , h))

-- What holds, or is refuted, has a derivation with no cut of the height
-- of its rank.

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

  derivable : ∀ {B} → Refutes model B → by-model ⊢[ fin (suc (rank B)) ∣ ρ ] ~ B ∷ Γ
  derivable (unequal d) = apart d (here refl)
  derivable equal = same (here refl)
  derivable (atom⁺ x) = fiction (here refl) x
  derivable (atom⁻ x) = fact (here refl) x
  derivable (andˡ r) = left (here refl) (fin-mono in-part) (derivable r)
  derivable (andʳ r) = right (here refl) (fin-mono in-part′) (derivable r)
  derivable (or-both r r′) =
    both (here refl) (fin-mono in-part) (derivable r) (fin-mono in-part′) (derivable r′)
  derivable (all-at {A} t r) = some (here refl) t (in-instance A t) (weaken (dual-instance A t) (derivable r))
  derivable (ex-every {A} f) =
    every (here refl) (λ t → fin (suc (rank (A [ t ])))) (in-instance A) λ t →
      weaken (dual-instance A t) (derivable (f t))

  holding : ∀ {Δ k} η p → Holds-in model (close η p) → by-model ⊢[ fin (suc (depth p)) ∣ k ] close η p ∷ Δ
  holding {Δ} {k} η p r =
    subst (λ j → by-model ⊢[ fin (suc j) ∣ k ] close η p ∷ Δ) (rank-form ⟪ η ⟫ p)
      (subst₂ (λ j C → by-model ⊢[ fin (suc j) ∣ k ] C ∷ Δ) (rank-~ (close η p)) (~~ (close η p)) (derivable r))

  refuting :
    ∀ {Δ k} η p → Refutes model (close η p) → by-model ⊢[ fin (suc (depth p)) ∣ k ] ~ close η p ∷ Δ
  refuting {Δ} {k} η p r =
    subst (λ j → by-model ⊢[ fin (suc j) ∣ k ] ~ close η p ∷ Δ) (rank-form ⟪ η ⟫ p) (derivable r)

-- Folding and unfolding any predicate, and running a program.

private
  E : Sequent → Set
  E = Embeds by-model

  small : ∀ {α β} → α < ω² → β < ω² → α ⊕ β < ω²
  small = ω^-sum

  small-fin : ∀ k → fin k < ω²
  small-fin k = <-trans (fin<ω k) ω<ω²

  firstˢ : ∀ α β → α < α ⊕ β ⊕ 𝟙
  firstˢ α β = ≤-< (≤⊕ α β) (<⊕𝟙 (α ⊕ β))

  secondˢ : ∀ α β → β < α ⊕ β ⊕ 𝟙
  secondˢ α β = ≤-< (⊕≤ α β) (<⊕𝟙 (α ⊕ β))

  arity-whole : ∀ p (args : List (Tm 0)) → length args ≡ arity p → whole (Atomic p args) ≡ true
  arity-whole p args l = does-so (length args ≟ᴺ arity p) l

  fact-of : ∀ η p args → length args ≡ arity p → ⟦ Atomic p args ⟧ (env η) → Fact by-model p (terms ⟪ η ⟫ args)
  fact-of η p args l h with held-if-true (Atomic p args) (arity-whole p args l) (agrees η) h
  ... | atom⁻ x = x

  fiction-of :
    ∀ η p args → length args ≡ arity p → ¬ ⟦ Atomic p args ⟧ (env η) → Fiction by-model p (terms ⟪ η ⟫ args)
  fiction-of η p args l n with refuted-if-false (Atomic p args) (arity-whole p args l) (agrees η) n
  ... | atom⁺ x = x

  unfold-step : ∀ {g} p args → length args ≡ arity p → E (g ⊦ Atomic p args) → E (g ⊦ unfold p args)
  unfold-step {g} p args l (h , sh , ρ , d) = h ⊕ H , small sh (small-fin _) , ρ , by-cases
    where
      H = fin (suc (depth (unfold p args)))

      by-cases : ∀ η → by-model ⊢[ h ⊕ H ∣ ρ ] close η (unfold p args) ∷ negs η g
      by-cases η with em {⟦ Atomic p args ⟧ (env η)}
      ... | yes t =
        raise (⊕≤ h H) (holding η (unfold p args)
          (held-if-true (unfold p args) (whole-unfold p args) (agrees η) (proj₂ (unfolds p args l (env η)) t)))
      ... | no f = raise (≤⊕ h H) (weaken there (drop (pos (fiction-of η p args l f)) (λ m → m) (d η)))

  folding : ∀ {g} p args → length args ≡ arity p → E (g ⊦ unfold p args) → E (g ⊦ Atomic p args)
  folding {g} p args l (h , sh , ρ , d) =
    h ⊕ H ⊕ 𝟙 , small (small sh (small-fin _)) (small-fin 1) , ρ ⊔ suc D , by-cases
    where
      D = depth (unfold p args)
      H = fin (suc D)

      by-cases : ∀ η → by-model ⊢[ h ⊕ H ⊕ 𝟙 ∣ ρ ⊔ suc D ] close η (Atomic p args) ∷ negs η g
      by-cases η with em {⟦ Atomic p args ⟧ (env η)}
      ... | yes t = fact (here refl) (fact-of η p args l t)
      ... | no f =
        cut (close η (unfold p args)) below
          (firstˢ h H)
          (weaken (λ { (here e) → here e ; (there m) → there (there m) }) (widen (ℕₚ.m≤m⊔n ρ (suc D)) (d η)))
          (secondˢ h H)
          (refuting η (unfold p args)
            (refuted-if-false (unfold p args) (whole-unfold p args) (agrees η)
              λ u → f (proj₁ (unfolds p args l (env η)) u)))
        where
          below : rank (close η (unfold p args)) <ⁿ ρ ⊔ suc D
          below =
            subst (λ k → suc k ≤ⁿ ρ ⊔ suc D) (sym (rank-form ⟪ η ⟫ (unfold p args))) (ℕₚ.m≤n⊔m ρ (suc D))

  run-fact :
    ∀ η {budget r code v depth} → eval budget r code ≡ just (v , depth)
    → Fact by-model Evaluates (terms ⟪ η ⟫ (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []))
  run-fact η {budget} {r} {code} {v} {depth} ran =
    fact-of η Evaluates (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []) refl evaluated
    where
      evaluated : ⟦ Atomic Evaluates (S.embed (numeral depth) ∷ S.embed r ∷ S.embed code ∷ S.embed v ∷ []) ⟧ (env η)
      evaluated
        rewrite embed-sem (numeral depth) (env η) | embed-sem r (env η) | embed-sem code (env η)
              | embed-sem v (env η)
        = eval-sound budget r code ran

  every-rule : Rule ⊤ → Bool
  every-rule _ = true

  step-embedsᶜ : ∀ r {s} → every-rule (forget r) ≡ true → Premises E r → step r ≡ just s → E s
  step-embedsᶜ (Fold p args (g ⊦ q)) _ e ok
    with then-just (does (length args ≟ᴺ arity p) ∧ does (q ≟ᶠ unfold p args)) ok
  ... | passed , refl with both-true (does (length args ≟ᴺ arity p)) passed
  ... | sameˡ , sameᵖ with is (q ≟ᶠ unfold p args) sameᵖ
  ... | refl = folding p args (is (length args ≟ᴺ arity p) sameˡ) e
  step-embedsᶜ (Unfold (g ⊦ Atomic p args)) _ e ok with then-just (does (length args ≟ᴺ arity p)) ok
  ... | passed , refl = unfold-step p args (is (length args ≟ᴺ arity p) passed) e
  step-embedsᶜ (Unfold (g ⊦ Equal _ _)) _ _ ()
  step-embedsᶜ (Unfold (g ⊦ Bot)) _ _ ()
  step-embedsᶜ (Unfold (g ⊦ And _ _)) _ _ ()
  step-embedsᶜ (Unfold (g ⊦ Or _ _)) _ _ ()
  step-embedsᶜ (Unfold (g ⊦ Imp _ _)) _ _ ()
  step-embedsᶜ (Unfold (g ⊦ All _)) _ _ ()
  step-embedsᶜ (Unfold (g ⊦ Ex _)) _ _ ()
  step-embedsᶜ (EvalRun budget r code) _ _ ok with eval budget r code in ran
  step-embedsᶜ (EvalRun budget r code) _ _ refl | just (v , depth) =
    𝟘 , small-fin 0 , 0 , λ η → fact (here refl) (run-fact η {budget} {r} {code} {v} {depth} ran)
  step-embedsᶜ (Assume p) _ e ok = step-embeds by-model (Assume p) refl e ok
  step-embedsᶜ (ImpI p a) _ e ok = step-embeds by-model (ImpI p a) refl e ok
  step-embedsᶜ (ImpE a b) _ e ok = step-embeds by-model (ImpE a b) refl e ok
  step-embedsᶜ (AndI a b) _ e ok = step-embeds by-model (AndI a b) refl e ok
  step-embedsᶜ (AndE1 a) _ e ok = step-embeds by-model (AndE1 a) refl e ok
  step-embedsᶜ (AndE2 a) _ e ok = step-embeds by-model (AndE2 a) refl e ok
  step-embedsᶜ (OrI1 a q) _ e ok = step-embeds by-model (OrI1 a q) refl e ok
  step-embedsᶜ (OrI2 p a) _ e ok = step-embeds by-model (OrI2 p a) refl e ok
  step-embedsᶜ (OrE a b c) _ e ok = step-embeds by-model (OrE a b c) refl e ok
  step-embedsᶜ (BotE p a) _ e ok = step-embeds by-model (BotE p a) refl e ok
  step-embedsᶜ (AllI x a) _ e ok = step-embeds by-model (AllI x a) refl e ok
  step-embedsᶜ (AllE t a) _ e ok = step-embeds by-model (AllE t a) refl e ok
  step-embedsᶜ (ExI q t a) _ e ok = step-embeds by-model (ExI q t a) refl e ok
  step-embedsᶜ (ExE x a b) _ e ok = step-embeds by-model (ExE x a b) refl e ok
  step-embedsᶜ (Refl t) _ e ok = step-embeds by-model (Refl t) refl e ok
  step-embedsᶜ (Subst m a b) _ e ok = step-embeds by-model (Subst m a b) refl e ok
  step-embedsᶜ (PairInj1 a) _ e ok = step-embeds by-model (PairInj1 a) refl e ok
  step-embedsᶜ (PairInj2 a) _ e ok = step-embeds by-model (PairInj2 a) refl e ok
  step-embedsᶜ (Clash a) _ e ok = step-embeds by-model (Clash a) refl e ok
  step-embedsᶜ (EqDec s t) _ e ok = step-embeds by-model (EqDec s t) refl e ok
  step-embedsᶜ (Induct m a b) _ e ok = step-embeds by-model (Induct m a b) refl e ok
  step-embedsᶜ (Cited n a) _ e ok = step-embeds by-model (Cited n a) refl e ok

module Including (mode : Logic) (leaf : mode ≡ withMP → E ([] ⊦ markovNil)) where
  open UsingFor mode every-rule E step-embedsᶜ leaf using (uses; within; checked)

  mutual
    all-used : ∀ π → uses π ≡ true
    all-used (markov-leaf _) = refl
    all-used (proof r) = all-within r

    all-within : ∀ r → within r ≡ true
    all-within (Assume p) = refl
    all-within (ImpI p a) = all-used a
    all-within (ImpE a b) = ∧-intro (all-used a) (all-used b)
    all-within (AndI a b) = ∧-intro (all-used a) (all-used b)
    all-within (AndE1 a) = all-used a
    all-within (AndE2 a) = all-used a
    all-within (OrI1 a q) = all-used a
    all-within (OrI2 p a) = all-used a
    all-within (OrE a b c) = ∧-intro (all-used a) (∧-intro (all-used b) (all-used c))
    all-within (BotE p a) = all-used a
    all-within (AllI x a) = all-used a
    all-within (AllE t a) = all-used a
    all-within (ExI q t a) = all-used a
    all-within (ExE x a b) = ∧-intro (all-used a) (all-used b)
    all-within (Refl t) = refl
    all-within (Subst m a b) = ∧-intro (all-used a) (all-used b)
    all-within (PairInj1 a) = all-used a
    all-within (PairInj2 a) = all-used a
    all-within (Clash a) = all-used a
    all-within (EqDec s t) = refl
    all-within (Induct m a b) = ∧-intro (all-used a) (all-used b)
    all-within (Fold p args a) = all-used a
    all-within (Unfold a) = all-used a
    all-within (EvalRun budget r code) = refl
    all-within (Cited n a) = all-used a

  embed : ∀ π {s} → replay π ≡ just s → E s
  embed π ok = checked π (all-used π) ok

-- Every proof the checker accepts, for every choice of trees, as a
-- derivation in the calculus that decides the atoms by the model, below
-- ω² and with cuts below a rank, both depending on the proof alone; and
-- with no cut, below ε₀.

embedding-classical :
  ∀ π {g p} → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-model ⊢[ h ∣ ρ ] close η p ∷ negs η g)
embedding-classical π accepted = Including.embed withoutMP (λ ()) π accepted

cut-free-classical :
  ∀ π {g p} → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-model ⊢[ tower ρ h ∣ 0 ] close η p ∷ negs η g)
cut-free-classical π accepted with embedding-classical π accepted
... | h , small , ρ , d = h , small , ρ , λ η → cut-free (d η)

-- No proof of falsity, by cut elimination.
consistent-classical : ∀ π → check π ≡ just ([] ⊦ Bot) → ⊥
consistent-classical π accepted with cut-free-classical π accepted
... | _ , _ , _ , d = no-falsity (d (λ _ → atom "Nil"))

-- The model is a base for the boundedness theorem: it says nothing of a
-- predicate's atoms of one argument, and the calculus agrees with it.

unary : ∀ p → proper p 1 ≡ false
unary Evaluates = refl
unary (SameType _) = refl
unary (SameMember _) = refl

modelled : ∀ p₀ → Base p₀
modelled p₀ = Std.model-base p₀ (unary p₀)

private
  shut : ∀ p₀ → proper p₀ 1 ≡ true → ⊥
  shut p₀ d with trans (sym d) (unary p₀)
  ... | ()

agreed : ∀ p₀ → Agrees by-model p₀ (base (modelled p₀))
agreed p₀ = record
  { facts = λ (_ , n) (_ , h) → n h
  ; fictions = λ (_ , h) (_ , n) → n h
  ; open⁺ = λ (d , _) → shut p₀ d
  ; open⁻ = λ (d , _) → shut p₀ d
  }

-- If the logic proves transfinite induction for an atom of one argument
-- along the order a formula defines, from hypotheses true in the model,
-- then for an ordinal α below ε₀ that the proof gives, no tree has rank
-- ω^α or more in that order, read in the model.
ti-bounded-classical :
  ∀ Prec p₀ π {g} → check π ≡ just (g ⊦ TI Prec p₀)
  → Σ[ α ∈ O ] ∀ η → (∀ {h} → h ∈ g → whole h ≡ true × ⟦ h ⟧ (env η))
    → ∀ s → ¬ Bounded.Out p₀ (modelled p₀) (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
ti-bounded-classical Prec p₀ π {g} accepted with cut-free-classical π accepted
... | h , _ , ρ , d =
  tower ρ h , λ η given →
    along-bounded η Prec p₀ (modelled p₀) (agreed p₀) (d η)
      (negs-refuted η g λ m → held-if-true _ (proj₁ (given m)) (agrees η) (proj₂ (given m)))

-- So the ordinals below ε₀ cannot be laid in order along an order whose
-- atoms the model decides, true in the model.
not-along-ε₀-classical :
  ∀ Prec p₀ → whole Prec ≡ true → ∀ π {g} → check π ≡ just (g ⊦ TI Prec p₀)
  → ∀ η → (∀ {h} → h ∈ g → whole h ≡ true × ⟦ h ⟧ (env η))
  → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (env η))
not-along-ε₀-classical Prec p₀ w π accepted η given f up with ti-bounded-classical Prec p₀ π accepted
... | α , limit =
  no-climb η Prec p₀ (modelled p₀) α (limit η given) f λ {β} {γ} p →
    held-if-true (Prec ⟨ f β , f γ ⟩) (trans (whole-subst _ Prec) w) (agrees η) (up p)
