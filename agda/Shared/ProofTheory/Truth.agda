{-# OPTIONS --safe #-}

-- Holding in a reading of the atoms, and truth.
--
-- A model of the predicates gives a reading of the atoms of those
-- predicates it decides: such an atom is false when it does not hold,
-- its negation when it does; the others are not read. What holds in that
-- reading is true in the model, as `Semantics` has it. And what is true
-- holds in it, if its atoms are all of predicates decided and what each
-- implication assumes has no quantifier: then whether that is true can
-- be told, and the implication holds because its premise is refuted or
-- its conclusion holds. So for such formulas holding is truth.
module Shared.ProofTheory.Truth where

open import Data.Bool using (Bool; true; false; _∧_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Integer using (ℤ)
open import Data.List using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_)
open import Shared.ProofTheory.Closing as Closing
open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_; _≟ᵖ_)
open import Shared.Reflection.FirstOrder as FirstOrder using (first-order)
open import Shared.Kernel.Names as Names
open import Base.Programs.Passed as Passed using (both-true; does-so)
open import Shared.Kernel.Step as Step using (check; _⊦_)
import Shared.Semantics.Semantics as Semantics
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Var; Pred; bound; free)
open S.Tree
open S.Tm
open S.Fm
open S.Pred
open import Shared.ProofTheory.Tait as Tait
open import Base.Ordinals.UpperBound as UpperBound

private
  variable
    n : ℕ

-- Which atoms are decided: by the predicate and the number of its
-- arguments.
Decided : Set
Decided = Pred → ℕ → Bool

-- No quantifier, and every atom decided.
plain : Decided → Fm n → Bool
plain d (Equal _ _) = true
plain d (Atomic p ts) = d p (length ts)
plain d Bot = true
plain d (And p q) = plain d p ∧ plain d q
plain d (Or p q) = plain d p ∧ plain d q
plain d (Imp p q) = plain d p ∧ plain d q
plain d (All _) = false
plain d (Ex _) = false

-- Every atom decided, and what each implication assumes plain.
ruled : Decided → Fm n → Bool
ruled d (Equal _ _) = true
ruled d (Atomic p ts) = d p (length ts)
ruled d Bot = true
ruled d (And p q) = ruled d p ∧ ruled d q
ruled d (Or p q) = ruled d p ∧ ruled d q
ruled d (Imp p q) = plain d p ∧ ruled d q
ruled d (All p) = ruled d p
ruled d (Ex p) = ruled d p

-- A substitution changes neither.

length-subs : ∀ {a b} (σ : Var a → Tm b) (ts : List (Tm a)) → length (S.subs σ ts) ≡ length ts
length-subs σ [] = refl
length-subs σ (t ∷ ts) = cong suc (length-subs σ ts)

plain-subst : ∀ d {a b} (σ : Var a → Tm b) (p : Fm a) → plain d (S.subst σ p) ≡ plain d p
plain-subst d σ (Equal _ _) = refl
plain-subst d σ (Atomic p ts) = cong (d p) (length-subs σ ts)
plain-subst d σ Bot = refl
plain-subst d σ (And p q) = cong₂ _∧_ (plain-subst d σ p) (plain-subst d σ q)
plain-subst d σ (Or p q) = cong₂ _∧_ (plain-subst d σ p) (plain-subst d σ q)
plain-subst d σ (Imp p q) = cong₂ _∧_ (plain-subst d σ p) (plain-subst d σ q)
plain-subst d σ (All _) = refl
plain-subst d σ (Ex _) = refl

ruled-subst : ∀ d {a b} (σ : Var a → Tm b) (p : Fm a) → ruled d (S.subst σ p) ≡ ruled d p
ruled-subst d σ (Equal _ _) = refl
ruled-subst d σ (Atomic p ts) = cong (d p) (length-subs σ ts)
ruled-subst d σ Bot = refl
ruled-subst d σ (And p q) = cong₂ _∧_ (ruled-subst d σ p) (ruled-subst d σ q)
ruled-subst d σ (Or p q) = cong₂ _∧_ (ruled-subst d σ p) (ruled-subst d σ q)
ruled-subst d σ (Imp p q) = cong₂ _∧_ (plain-subst d σ p) (ruled-subst d σ q)
ruled-subst d σ (All p) = ruled-subst d (S.under σ) p
ruled-subst d σ (Ex p) = ruled-subst d (S.under σ) p

ruled-pair : ∀ d (Prec : Fm 2) → ruled d Prec ≡ true → ∀ u t → ruled d (Prec ⟨ u , t ⟩) ≡ true
ruled-pair d Prec r u t = trans (ruled-subst d _ Prec) r

-- The tree a closed term of the calculus is.
unlift : Term 0 → Tree
unlift (atom s) = atom s
unlift (l ∙ r) = unlift l ∙ unlift r
unlift (var ())

unlift-lift : (u : Tree) → unlift (lift u) ≡ u
unlift-lift (atom s) = refl
unlift-lift (l ∙ r) = cong₂ _∙_ (unlift-lift l) (unlift-lift r)

private
  ne-same : ∀ {ι : Reading} {s t} → Refutes ι (ne s t) → s ≡ t
  ne-same equal = refl

  eq-differ : ∀ {ι : Reading} {s t} → Refutes ι (eq s t) → s ≢ t
  eq-differ (unequal d) = d

module Model
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℤ → Tree → Tree → Set)
  (Memberᴹ : ℤ → Tree → Tree → Tree → Set)
  (decided : Decided)
  (decide : ∀ p vs → decided p (length vs) ≡ true → Dec (Semantics.holds Evalᴹ Typeᴹ Memberᴹ p vs))
  where

  open Semantics Evalᴹ Typeᴹ Memberᴹ

  -- The atoms decided, read in the model.
  model : Reading
  model = record
    { pos-false = λ p ts → decided p (length ts) ≡ true × ¬ holds p (map unlift ts)
    ; neg-false = λ p ts → decided p (length ts) ≡ true × holds p (map unlift ts)
    }

  -- A base for the boundedness theorem, for a predicate whose atoms of
  -- one argument are not decided.
  model-base : ∀ p₀ → decided p₀ 1 ≡ false → Base p₀
  model-base p₀ undecided = record
    { base = model
    ; exclusive = λ (_ , n) (_ , h) → n h
    ; silent⁺ = λ (d , _) → absurd d
    ; silent⁻ = λ (d , _) → absurd d
    }
    where
      absurd : decided p₀ 1 ≡ true → ⊥
      absurd d with trans (sym d) undecided
      ... | ()

  -- A reading of the variables in the calculus agrees with trees for them.
  _≈_ : Val n 0 → Env n → Set
  κ ≈ η = ∀ v → κ v ≡ lift (η v)

  private
    term-agrees : ∀ {κ : Val n 0} {η} → κ ≈ η → (t : Tm n) → termᵗ κ t ≡ lift (⟦ t ⟧ᵗ η)
    term-agrees e (atom s) = refl
    term-agrees e (l ∙ r) = cong₂ _∙_ (term-agrees e l) (term-agrees e r)
    term-agrees e (var v) = e v

    terms-agree :
      ∀ {κ : Val n 0} {η} → κ ≈ η → (ts : List (Tm n)) → map unlift (terms κ ts) ≡ ⟦ ts ⟧ˢ η
    terms-agree e [] = refl
    terms-agree e (t ∷ ts) =
      cong₂ _∷_ (trans (cong unlift (term-agrees e t)) (unlift-lift _)) (terms-agree e ts)

    length-terms : ∀ {κ : Val n 0} (ts : List (Tm n)) → length (terms κ ts) ≡ length ts
    length-terms [] = refl
    length-terms (t ∷ ts) = cong ℕ.suc (length-terms ts)

    length-sem : ∀ (ts : List (Tm n)) η → length (⟦ ts ⟧ˢ η) ≡ length ts
    length-sem [] η = refl
    length-sem (t ∷ ts) η = cong ℕ.suc (length-sem ts η)

    under-agrees : ∀ {κ : Val n 0} {η} → κ ≈ η → ∀ u → (λ v → sub (u ▸) (↑ κ v)) ≈ (η ▹ u)
    under-agrees e u (bound zero) = refl
    under-agrees e u (bound (suc i)) = ground (trans (cong wk (e (bound i))) (wk-lift _)) (u ▸)
    under-agrees e u (free x) = ground (trans (cong wk (e (free x))) (wk-lift _)) (u ▸)

    -- The instance of a quantified formula, read.
    instance′ : ∀ (κ : Val n 0) (q : Fm (ℕ.suc n)) u → form (↑ κ) q [ u ] ≡ form (λ v → sub (u ▸) (↑ κ v)) q
    instance′ κ q u = substᶠ-form (u ▸) (↑ κ) q

    instance~ :
      ∀ (κ : Val n 0) (q : Fm (ℕ.suc n)) u → (~ form (↑ κ) q) [ u ] ≡ ~ form (λ v → sub (u ▸) (↑ κ v)) q
    instance~ κ q u = trans (~-sub (u ▸) (form (↑ κ) q)) (cong ~_ (instance′ κ q u))

  -- What holds in the reading is true, and what is refuted is not.
  mutual
    holds-true : ∀ (p : Fm n) {η} {κ : Val n 0} → κ ≈ η → Refutes model (~ form κ p) → ⟦ p ⟧ η
    holds-true (Equal s t) e r =
      lift-injective (trans (sym (term-agrees e s)) (trans (ne-same r) (term-agrees e t)))
    holds-true (Atomic p ts) e (atom⁻ (_ , h)) = subst (holds p) (terms-agree e ts) h
    holds-true Bot e r with () ← eq-differ r refl
    holds-true (And p q) e (or-both r r′) = holds-true p e r , holds-true q e r′
    holds-true (Or p q) e (andˡ r) = inj₁ (holds-true p e r)
    holds-true (Or p q) e (andʳ r) = inj₂ (holds-true q e r)
    holds-true (Imp p q) {κ = κ} e (andˡ r) a =
      ⊥-elim (refuted-false p e (subst (Refutes model) (~~ (form κ p)) r) a)
    holds-true (Imp p q) e (andʳ r) a = holds-true q e r
    holds-true (All q) {κ = κ} e (ex-every f) u =
      holds-true q (under-agrees e u) (subst (Refutes model) (instance~ κ q u) (f u))
    holds-true (Ex q) {κ = κ} e (all-at u r) =
      u , holds-true q (under-agrees e u) (subst (Refutes model) (instance~ κ q u) r)

    refuted-false : ∀ (p : Fm n) {η} {κ : Val n 0} → κ ≈ η → Refutes model (form κ p) → ¬ ⟦ p ⟧ η
    refuted-false (Equal s t) e r h =
      eq-differ r (trans (term-agrees e s) (trans (cong lift h) (sym (term-agrees e t))))
    refuted-false (Atomic p ts) e (atom⁺ (_ , n)) h = n (subst (holds p) (sym (terms-agree e ts)) h)
    refuted-false Bot e r ()
    refuted-false (And p q) e (andˡ r) (a , _) = refuted-false p e r a
    refuted-false (And p q) e (andʳ r) (_ , b) = refuted-false q e r b
    refuted-false (Or p q) e (or-both r _) (inj₁ a) = refuted-false p e r a
    refuted-false (Or p q) e (or-both _ r) (inj₂ b) = refuted-false q e r b
    refuted-false (Imp p q) e (or-both r r′) f = refuted-false q e r′ (f (holds-true p e r))
    refuted-false (All q) {κ = κ} e (all-at u r) f =
      refuted-false q (under-agrees e u) (subst (Refutes model) (instance′ κ q u) r) (f u)
    refuted-false (Ex q) {κ = κ} e (ex-every g) (u , h) =
      refuted-false q (under-agrees e u) (subst (Refutes model) (instance′ κ q u) (g u)) h

  private
    halves : ∀ {b c} → b ∧ c ≡ true → (b ≡ true) × (c ≡ true)
    halves {b} = both-true b

  -- Whether a plain formula is true can be told.
  decide-plain : ∀ (p : Fm n) → plain decided p ≡ true → ∀ η → Dec (⟦ p ⟧ η)
  decide-plain (Equal s t) _ η = ⟦ s ⟧ᵗ η ≟ᵗʳᵉᵉ ⟦ t ⟧ᵗ η
  decide-plain (Atomic p ts) d η = decide p (⟦ ts ⟧ˢ η) (trans (cong (decided p) (length-sem ts η)) d)
  decide-plain Bot _ η = no λ ()
  decide-plain (And p q) d η with halves {plain decided p} d
  ... | dp , dq with decide-plain p dp η | decide-plain q dq η
  ...   | yes a | yes b = yes (a , b)
  ...   | no na | _ = no λ (a , _) → na a
  ...   | _ | no nb = no λ (_ , b) → nb b
  decide-plain (Or p q) d η with halves {plain decided p} d
  ... | dp , dq with decide-plain p dp η | decide-plain q dq η
  ...   | yes a | _ = yes (inj₁ a)
  ...   | _ | yes b = yes (inj₂ b)
  ...   | no na | no nb = no λ { (inj₁ a) → na a ; (inj₂ b) → nb b }
  decide-plain (Imp p q) d η with halves {plain decided p} d
  ... | dp , dq with decide-plain p dp η | decide-plain q dq η
  ...   | _ | yes b = yes λ _ → b
  ...   | no na | _ = yes λ a → ⊥-elim (na a)
  ...   | yes a | no nb = no λ f → nb (f a)

  private
    plain-ruled : ∀ (p : Fm n) → plain decided p ≡ true → ruled decided p ≡ true
    plain-ruled (Equal _ _) d = d
    plain-ruled (Atomic _ _) d = d
    plain-ruled Bot d = d
    plain-ruled (And p q) d with halves {plain decided p} d
    ... | dp , dq rewrite plain-ruled p dp | plain-ruled q dq = refl
    plain-ruled (Or p q) d with halves {plain decided p} d
    ... | dp , dq rewrite plain-ruled p dp | plain-ruled q dq = refl
    plain-ruled (Imp p q) d with halves {plain decided p} d
    ... | dp , dq rewrite dp | plain-ruled q dq = refl

  -- What is true holds in the reading, if ruled; what is plain and not
  -- true is refuted in it.
  mutual
    true-holds :
      ∀ (p : Fm n) → ruled decided p ≡ true → ∀ {η} {κ : Val n 0} → κ ≈ η → ⟦ p ⟧ η
      → Refutes model (~ form κ p)
    true-holds (Equal s t) _ e h =
      subst (λ x → Refutes model (ne (termᵗ _ s) x)) (trans (term-agrees e s) (trans (cong lift h)
        (sym (term-agrees e t)))) equal
    true-holds (Atomic p ts) d e h =
      atom⁻ (trans (cong (decided p) (length-terms ts)) d , subst (holds p) (sym (terms-agree e ts)) h)
    true-holds Bot _ e ()
    true-holds (And p q) d e (a , b) with halves {ruled decided p} d
    ... | dp , dq = or-both (true-holds p dp e a) (true-holds q dq e b)
    true-holds (Or p q) d e h with halves {ruled decided p} d
    ... | dp , dq with h
    ...   | inj₁ a = andˡ (true-holds p dp e a)
    ...   | inj₂ b = andʳ (true-holds q dq e b)
    true-holds (Imp p q) d {η} {κ} e f with halves {plain decided p} d
    ... | dp , dq with decide-plain p dp η
    ...   | yes a = andʳ (true-holds q dq e (f a))
    ...   | no na = andˡ (subst (Refutes model) (sym (~~ (form κ p))) (false-refuted p dp e na))
    true-holds (All q) d {κ = κ} e f =
      ex-every λ u → subst (Refutes model) (sym (instance~ κ q u)) (true-holds q d (under-agrees e u) (f u))
    true-holds (Ex q) d {κ = κ} e (u , h) =
      all-at u (subst (Refutes model) (sym (instance~ κ q u)) (true-holds q d (under-agrees e u) h))

    false-refuted :
      ∀ (p : Fm n) → plain decided p ≡ true → ∀ {η} {κ : Val n 0} → κ ≈ η → ¬ ⟦ p ⟧ η
      → Refutes model (form κ p)
    false-refuted (Equal s t) _ e n =
      unequal λ same → n (lift-injective (trans (sym (term-agrees e s)) (trans same (term-agrees e t))))
    false-refuted (Atomic p ts) d e n =
      atom⁺ (trans (cong (decided p) (length-terms ts)) d , λ h → n (subst (holds p) (terms-agree e ts) h))
    false-refuted Bot _ e n = equal
    false-refuted (And p q) d {η} e n with halves {plain decided p} d
    ... | dp , dq with decide-plain p dp η
    ...   | yes a = andʳ (false-refuted q dq e λ b → n (a , b))
    ...   | no na = andˡ (false-refuted p dp e na)
    false-refuted (Or p q) d e n with halves {plain decided p} d
    ... | dp , dq = or-both (false-refuted p dp e λ a → n (inj₁ a)) (false-refuted q dq e λ b → n (inj₂ b))
    false-refuted (Imp p q) d {η} e n with halves {plain decided p} d
    ... | dp , dq with decide-plain p dp η
    ...   | yes a = or-both (true-holds p (plain-ruled p dp) e a) (false-refuted q dq e λ b → n λ _ → b)
    ...   | no na = ⊥-elim (n λ a → ⊥-elim (na a))

  -- Formulas whose truth can be told and which are refuted when false:
  -- plain ones, what says of a variable that it is no pair, and
  -- conjunctions of these; and existentials and disjunctions of those.

  data Told {n : ℕ} : Fm n → Set where
    plain′ : ∀ {p} → plain decided p ≡ true → Told p
    no-pair :
      ∀ (i : Fin n) → Told (All (All (Imp (Equal (var (bound (suc (suc i)))) (var (bound 1F) ∙ var (bound 0F))) Bot)))
    and′ : ∀ {p q} → Told p → Told q → Told (And p q)

  data Sought {n : ℕ} : Fm n → Set where
    told : ∀ {p} → Told p → Sought p
    ex : ∀ {p} → Sought p → Sought (Ex p)
    or′ : ∀ {p q} → Sought p → Sought q → Sought (Or p q)

  private
    told-decide : ∀ {p : Fm n} → Told p → ∀ η → Dec (⟦ p ⟧ η)
    told-decide (plain′ {p} d) η = decide-plain p d η
    told-decide (no-pair i) η with η (bound i)
    ... | atom _ = yes λ x y ()
    ... | l ∙ r = no λ f → f l r refl
    told-decide (and′ t u) η with told-decide t η | told-decide u η
    ... | yes a | yes b = yes (a , b)
    ... | no na | _ = no λ (a , _) → na a
    ... | _ | no nb = no λ (_ , b) → nb b

    told-refuted : ∀ {p : Fm n} → Told p → ∀ {η} {κ : Val n 0} → κ ≈ η → ¬ ⟦ p ⟧ η → Refutes model (form κ p)
    told-refuted (plain′ {p} d) e n = false-refuted p d e n
    told-refuted {n} (no-pair i) {η} {κ} e n′ = by-shape (η (bound i)) refl
      where
        Q : Fm (suc (suc n))
        Q = Imp (Equal (var (bound (suc (suc i)))) (var (bound 1F) ∙ var (bound 0F))) Bot

        absurd : ∀ {s} {x y : Tree} → atom s ≡ x ∙ y → ⊥
        absurd ()

        by-shape : ∀ u → η (bound i) ≡ u → Refutes model (form κ (All (All Q)))
        by-shape (atom s) at = ⊥-elim (n′ λ x y eq → absurd (trans (sym at) eq))
        by-shape (l ∙ r) at =
          all-at l (subst (Refutes model) (sym (instance′ κ (All Q) l))
            (all-at r (subst (Refutes model) (sym (instance′ (λ v → sub (l ▸) (↑ κ v)) Q r))
              (false-refuted Q refl (under-agrees (under-agrees e l) r) λ f → f at))))
    told-refuted (and′ {p} t u) {η} e n with told-decide t η
    ... | yes a = andʳ (told-refuted u e λ b → n (a , b))
    ... | no na = andˡ (told-refuted t e na)

  sought-refuted : ∀ {p : Fm n} → Sought p → ∀ {η} {κ : Val n 0} → κ ≈ η → ¬ ⟦ p ⟧ η → Refutes model (form κ p)
  sought-refuted (told t) e n = told-refuted t e n
  sought-refuted (ex {q} s) {κ = κ} e n =
    ex-every λ u → subst (Refutes model) (sym (instance′ κ q u)) (sought-refuted s (under-agrees e u) λ h → n (u , h))
  sought-refuted (or′ s s′) e n =
    or-both (sought-refuted s e λ a → n (inj₁ a)) (sought-refuted s′ e λ b → n (inj₂ b))

  -- With trees for the names.

  env : Trees → Env 0
  env η (free x) = η x

  agrees : ∀ η → ⟪ η ⟫ ≈ env η
  agrees η (free x) = refl

  holds-is-true : ∀ η p → Holds-in model (close η p) → ⟦ p ⟧ (env η)
  holds-is-true η p = holds-true p (agrees η)

  true-is-held : ∀ η p → ruled decided p ≡ true → ⟦ p ⟧ (env η) → Holds-in model (close η p)
  true-is-held η p d = true-holds p d (agrees η)

  -- So, with a model for the base: if the fragment proves, from
  -- hypotheses true in the model, transfinite induction along the order
  -- a ruled formula defines, then the ordinals below ε₀ cannot be laid
  -- in order along the order that formula is, true in the model.
  not-along-ε₀-true :
    ∀ Hyp Prec p₀ (undecided : decided p₀ 1 ≡ false) π → first-order π ≡ true
    → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
    → ruled decided Hyp ≡ true → ruled decided Prec ≡ true
    → ∀ η → ⟦ Hyp ⟧ (env η)
    → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (env η))
  not-along-ε₀-true Hyp Prec p₀ undecided π used accepted rh rp η held f up =
    not-along-ε₀-under Hyp Prec p₀ (model-base p₀ undecided) π used accepted η
      (true-is-held η Hyp rh held) f λ {β} {γ} p →
        true-is-held η (Prec ⟨ f β , f γ ⟩) (ruled-pair decided Prec rp (f β) (f γ)) (up p)

-- The truth of `FirstOrder`, in which no predicate holds: every atom but
-- those of p₀ read as false. If the fragment proves transfinite
-- induction for p₀ along the order a ruled formula defines, the
-- ordinals below ε₀ cannot be laid in order along it, read as true.
module _ (p₀ : Pred) where

  -- The predicates other than p₀.
  besides : Decided
  besides p _ = not (does (p ≟ᵖ p₀))

  private
    undecided : besides p₀ 1 ≡ false
    undecided rewrite does-so (p₀ ≟ᵖ p₀) refl = refl

    bare : ∀ p vs → ¬ Semantics.holds (λ _ _ _ _ → ⊥) (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) p vs
    bare Evaluates [] ()
    bare Evaluates (_ ∷ []) ()
    bare Evaluates (_ ∷ _ ∷ []) ()
    bare Evaluates (_ ∷ _ ∷ _ ∷ []) ()
    bare Evaluates (_ ∷ _ ∷ _ ∷ _ ∷ []) ()
    bare Evaluates (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) ()
    bare (SameType _) [] ()
    bare (SameType _) (_ ∷ []) ()
    bare (SameType _) (_ ∷ _ ∷ []) ()
    bare (SameType _) (_ ∷ _ ∷ _ ∷ _) ()
    bare (SameMember _) [] ()
    bare (SameMember _) (_ ∷ []) ()
    bare (SameMember _) (_ ∷ _ ∷ []) ()
    bare (SameMember _) (_ ∷ _ ∷ _ ∷ []) ()
    bare (SameMember _) (_ ∷ _ ∷ _ ∷ _ ∷ _) ()

  module Bare = Model (λ _ _ _ _ → ⊥) (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) besides (λ p vs _ → no (bare p vs))

  not-along-ε₀-true-bare :
    ∀ Prec π → first-order π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀) → ruled besides Prec ≡ true
    → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → FirstOrder.⟦ Prec ⟨ f β , f γ ⟩ ⟧ (Bare.env η))
  not-along-ε₀-true-bare Prec π used accepted rp η f up =
    not-along-ε₀-from Prec p₀ (Bare.model-base p₀ undecided) π used accepted η (λ ()) f
      λ {β} {γ} p → Bare.true-is-held η (Prec ⟨ f β , f γ ⟩) (ruled-pair besides Prec rp (f β) (f γ)) (up p)
