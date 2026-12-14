{-# OPTIONS --safe #-}

-- How code evaluates, as rules of the logic with evaluation at any terms.
--
-- The theorems of `Unfolded`, `Applied` and `Folded` are closed formulas,
-- quantified over the depth, the environment, the code and the value.
-- Instantiated one variable at a time at terms that are not given, the
-- substitution under the binders left does not compute; put in all at
-- once, as one substitution for every bound variable, it does. So here
-- each theorem is a rule at any terms, and what an unfolding introduces
-- is given names for what follows. Code built of variables, quotations
-- and pairs has one value, which it has at every depth.
module Shared.ProofTheory.Evaluating where

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F; 7F; 8F)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Unit using (⊤)
open import Data.Vec using (Vec; []; _∷_)
import Data.Vec as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Shared.Kernel.Names as Names
open import Shared.Kernel.Substitution as Substitution using (subst-subst; subst-cong; subst-var; instantiate-weaken)
open import Shared.Kernel.Syntax as Syntax
open import Base.Programs.Unfolded as Unfolded
open import Shared.ProofTheory.Applied as Applied
open import Base.Programs.Folded as Folded

private
  variable
    n : ℕ
    Γ Δ : List (Fm 0)
    G p q : Fm 0
    k r s a b c e f t u v w x y : Tm 0

-- Terms for the bound variables, the nearest first; names stay.

⟦_⟧ : Vec (Tm 0) n → Var n → Tm 0
⟦ ts ⟧ (bound i) = V.lookup ts i
⟦ ts ⟧ (free x) = var (free x)

Allⁿ : Fm n → Fm 0
Allⁿ {zero} B = B
Allⁿ {suc n} B = Allⁿ {n} (All B)

private
  opened : (ts : Vec (Tm 0) n) (t : Tm 0) (B : Fm (suc n))
    → instantiate t (subst (under ⟦ ts ⟧) B) ≡ subst ⟦ t ∷ ts ⟧ B
  opened ts t B = trans (subst-subst (under ⟦ ts ⟧) (at t) B) (subst-cong alike B)
    where
      alike : ∀ z → sub (at t) (under ⟦ ts ⟧ z) ≡ ⟦ t ∷ ts ⟧ z
      alike (bound zero) = refl
      alike (bound (suc i)) = instantiate-weaken t (V.lookup ts i)
      alike (free x) = refl

  begun : (B : Fm 0) → subst ⟦ [] ⟧ B ≡ B
  begun = subst-var λ { (bound ()) ; (free x) → refl }

  at-one : ∀ t (B : Fm 1) → instantiate t B ≡ subst ⟦ t ∷ [] ⟧ B
  at-one t = subst-cong λ { (bound zero) → refl ; (free x) → refl }

  rehyp : p ≡ q → q ∷ Γ ⊩ G → p ∷ Γ ⊩ G
  rehyp e = weak λ { (here h) → here (trans h (sym e)) ; (there m) → there m }

-- The hypotheses after the first, among more.
keep : Γ ⊆ Δ → p ∷ Γ ⊆ p ∷ Δ
keep s (here e) = here e
keep s (there m) = there (s m)

-- What is proved, as a hypothesis.
cut : Γ ⊩ p → p ∷ Γ ⊩ G → Γ ⊩ G
cut d e = impE (impI e) d

∀ᵗ : (ts : Vec (Tm 0) n) (B : Fm (suc n)) → Γ ⊩ subst ⟦ ts ⟧ (All B) → ∀ t → Γ ⊩ subst ⟦ t ∷ ts ⟧ B
∀ᵗ ts B d t = conv (opened ts t B) (allE d t)

∃ᵗ : (ts : Vec (Tm 0) n) (B : Fm (suc n)) → Γ ⊩ subst ⟦ ts ⟧ (Ex B)
  → ((y : Name) → subst ⟦ ‵ y ∷ ts ⟧ B ∷ Γ ⊩ G) → Γ ⊩ G
∃ᵗ ts B d go = exE d λ y → rehyp (opened ts (‵ y) B) (go y)

-- A theorem, at terms for its variables, the innermost first.
inst : (B : Fm n) (ts : Vec (Tm 0) n) → [] ⊩ Allⁿ B → Γ ⊩ subst ⟦ ts ⟧ B
inst {zero} B [] d = conv (sym (begun B)) (weak (λ ()) d)
inst {suc n} B (t ∷ ts) d = ∀ᵗ ts B (inst (All B) ts d) t

-- Equality.

pair-eq : Γ ⊩ Equal a c → Γ ⊩ Equal b e → Γ ⊩ Equal (a ∙ b) (c ∙ e)
pair-eq {c = c} {b = b} e₁ e₂ = ≡trans (left b e₁) (right c e₂)

-- A pair is not an atom.
not-pair : Γ ⊩ instantiate u notPair → Γ ⊩ Equal u (x ∙ y) → Γ ⊩ Bot
not-pair {u = u} {x = x} {y = y} np e =
  impE (∀ᵗ (x ∷ u ∷ []) (Imp (Equal (# 2F) (# 1F ∙ # 0F)) Bot)
          (∀ᵗ (u ∷ []) (All (Imp (Equal (# 2F) (# 1F ∙ # 0F)) Bot)) (conv (at-one u notPair) np) x) y)
    e

nil-atom : Γ ⊩ instantiate Nil notPair
nil-atom = allI _ λ x → allI _ λ y → impI (clash h0 refl)

-- Unfolding.

split⁻ :
  Γ ⊩ Eval k r (CSplit s a b) v
  → ((x y : Name) → And (Eval k r s (‵ x ∙ ‵ y)) (Eval k (‵ x ∙ ‵ y ∙ r) a v) ∷ Γ ⊩ G)
  → ((u : Name) → And (Eval k r s (‵ u)) (And (instantiate (‵ u) notPair) (Eval k r b v)) ∷ Γ ⊩ G)
  → Γ ⊩ G
split⁻ {k = k} {r = r} {s = s} {a = a} {b = b} {v = v} d onPair onAtom =
  orE (impE (inst _ ts split-inv) d)
    (∃ᵗ ts (Ex (And (Eval (# 7F) (# 6F) (# 5F) (# 1F ∙ # 0F)) (Eval (# 7F) (# 1F ∙ # 0F ∙ # 6F) (# 4F) (# 2F))))
      h0 λ x →
      ∃ᵗ (‵ x ∷ ts) (And (Eval (# 7F) (# 6F) (# 5F) (# 1F ∙ # 0F)) (Eval (# 7F) (# 1F ∙ # 0F ∙ # 6F) (# 4F) (# 2F)))
        h0 λ y → weak (keep λ m → there (there m)) (onPair x y))
    (∃ᵗ ts (And (Eval (# 6F) (# 5F) (# 4F) (# 0F))
             (And (instantiateWith (# 0F) notPair) (Eval (# 6F) (# 5F) (# 2F) (# 1F))))
      h0 λ u → weak (keep there) (onAtom u))
  where
    ts = v ∷ b ∷ a ∷ s ∷ r ∷ k ∷ []

eq⁻ :
  Γ ⊩ Eval k r (CEq a b t e) v
  → ((x : Name) → And (Eval k r a (‵ x)) (And (Eval k r b (‵ x)) (Eval k r t v)) ∷ Γ ⊩ G)
  → ((x y : Name)
     → And (Eval k r a (‵ x)) (And (Eval k r b (‵ y)) (And (Imp (Equal (‵ x) (‵ y)) Bot) (Eval k r e v)))
       ∷ Γ ⊩ G)
  → Γ ⊩ G
eq⁻ {k = k} {r = r} {a = a} {b = b} {t = t} {e = e} {v = v} d onSame onDifferent =
  orE (impE (inst _ ts eq-inv) d)
    (∃ᵗ ts (And (Eval (# 7F) (# 6F) (# 5F) (# 0F)) (And (Eval (# 7F) (# 6F) (# 4F) (# 0F)) (Eval (# 7F) (# 6F) (# 3F) (# 1F))))
      h0 λ x → weak (keep there) (onSame x))
    (∃ᵗ ts (Ex different) h0 λ x → ∃ᵗ (‵ x ∷ ts) different h0 λ y →
      weak (keep λ m → there (there m)) (onDifferent x y))
  where
    ts = v ∷ e ∷ t ∷ b ∷ a ∷ r ∷ k ∷ []

    different : Fm 9
    different =
      And (Eval (# 8F) (# 7F) (# 6F) (# 1F)) (And (Eval (# 8F) (# 7F) (# 5F) (# 0F))
        (And (Imp (Equal (# 1F) (# 0F)) Bot) (Eval (# 8F) (# 7F) (# 3F) (# 2F))))

app⁻ :
  Γ ⊩ Eval k r (CApp f a) v
  → ((j s b u : Name)
     → And (Eval (‵ j) r f (Clo (‵ s) (‵ b))) (And (Eval (‵ j) r a (‵ u)) (Eval (‵ j) (‵ u ∙ ‵ s) (‵ b) v))
       ∷ Γ ⊩ G)
  → Γ ⊩ G
app⁻ {k = k} {r = r} {f = f} {a = a} {v = v} d go =
  ∃ᵗ ts (Ex (Ex (Ex body))) (impE (inst _ ts app-inv) d) λ j →
  ∃ᵗ (‵ j ∷ ts) (Ex (Ex body)) h0 λ s →
  ∃ᵗ (‵ s ∷ ‵ j ∷ ts) (Ex body) h0 λ b →
  ∃ᵗ (‵ b ∷ ‵ s ∷ ‵ j ∷ ts) body h0 λ u →
  weak (keep λ m → there (there (there m))) (go j s b u)
  where
    ts = v ∷ a ∷ f ∷ r ∷ k ∷ []

    body : Fm 9
    body = And (Eval (# 3F) (# 7F) (# 6F) (Clo (# 2F) (# 1F))) (And (Eval (# 3F) (# 7F) (# 5F) (# 0F)) (Eval (# 3F) (# 0F ∙ # 2F) (# 1F) (# 4F)))

pair⁻ :
  Γ ⊩ Eval k r (CPair a b) v
  → ((x y : Name) → And (Equal v (‵ x ∙ ‵ y)) (And (Eval k r a (‵ x)) (Eval k r b (‵ y))) ∷ Γ ⊩ G)
  → Γ ⊩ G
pair⁻ {k = k} {r = r} {a = a} {b = b} {v = v} d go =
  ∃ᵗ ts (Ex body) (impE (inst _ ts pair-inv) d) λ x → ∃ᵗ (‵ x ∷ ts) body h0 λ y → weak (keep there) (go x y)
  where
    ts = v ∷ b ∷ a ∷ r ∷ k ∷ []

    body : Fm 7
    body = And (Equal (# 2F) (# 1F ∙ # 0F)) (And (Eval (# 6F) (# 5F) (# 4F) (# 1F)) (Eval (# 6F) (# 5F) (# 3F) (# 0F)))

quote⁻ : Γ ⊩ Eval k r (CQuote t) v → Γ ⊩ Equal v t
quote⁻ {k = k} {r = r} {t = t} {v = v} d = impE (inst _ (v ∷ t ∷ r ∷ k ∷ []) quote-inv) d

stuck⁻ : Γ ⊩ Eval k r (atom "Stuck") v → Γ ⊩ Bot
stuck⁻ {k = k} {r = r} {v = v} d = impE (inst _ (v ∷ r ∷ k ∷ []) stuck-inv) d

here⁻ : Γ ⊩ Eval k (u ∙ r) (CVar Zero) x → Γ ⊩ Equal x u
here⁻ {k = k} {u = u} {r = r} {x = x} d = impE (inst _ (x ∷ r ∷ u ∷ k ∷ []) var-here) d

there⁻ : Γ ⊩ Eval k (u ∙ r) (CVar (Succ c)) x → Γ ⊩ Eval k r (CVar c) x
there⁻ {k = k} {u = u} {r = r} {c = c} {x = x} d = impE (inst _ (x ∷ c ∷ r ∷ u ∷ k ∷ []) var-there) d

-- Folding.

quote⁺ : Γ ⊩ Eval k r (CQuote t) t
quote⁺ {k = k} {r = r} {t = t} = inst _ (t ∷ r ∷ k ∷ []) quote-fwd

here⁺ : Γ ⊩ Eval k (u ∙ r) (CVar Zero) u
here⁺ {k = k} {u = u} {r = r} = inst _ (r ∷ u ∷ k ∷ []) var-here-fwd

there⁺ : Γ ⊩ Eval k r (CVar c) x → Γ ⊩ Eval k (u ∙ r) (CVar (Succ c)) x
there⁺ {k = k} {r = r} {c = c} {x = x} {u = u} d = impE (inst _ (x ∷ c ∷ r ∷ u ∷ k ∷ []) var-there-fwd) d

pair⁺ : Γ ⊩ Eval k r a x → Γ ⊩ Eval k r b y → Γ ⊩ Eval k r (CPair a b) (x ∙ y)
pair⁺ {k = k} {r = r} {a = a} {x = x} {b = b} {y = y} d e = impE (impE (inst _ (y ∷ x ∷ b ∷ a ∷ r ∷ k ∷ []) pair-fwd) d) e

app⁺ :
  Γ ⊩ Eval k r f (Clo s b) → Γ ⊩ Eval k r a u → Γ ⊩ Eval k (u ∙ s) b v → Γ ⊩ Eval (Succ k) r (CApp f a) v
app⁺ {k = k} {r = r} {f = f} {s = s} {b = b} {a = a} {u = u} {v = v} d e g =
  impE (impE (impE (inst _ (v ∷ u ∷ b ∷ s ∷ a ∷ f ∷ r ∷ k ∷ []) app-fwd) d) e) g

split-pair⁺ : Γ ⊩ Eval k r s (x ∙ y) → Γ ⊩ Eval k (x ∙ y ∙ r) a v → Γ ⊩ Eval k r (CSplit s a b) v
split-pair⁺ {k = k} {r = r} {s = s} {x = x} {y = y} {a = a} {v = v} {b = b} d e =
  impE (impE (inst _ (y ∷ x ∷ v ∷ b ∷ a ∷ s ∷ r ∷ k ∷ []) split-pair-fwd) d) e

split-atom⁺ :
  Γ ⊩ Eval k r s u → Γ ⊩ instantiate u notPair → Γ ⊩ Eval k r b v → Γ ⊩ Eval k r (CSplit s a b) v
split-atom⁺ {k = k} {r = r} {s = s} {u = u} {b = b} {v = v} {a = a} d np e =
  impE (impE (impE (inst _ (u ∷ v ∷ b ∷ a ∷ s ∷ r ∷ k ∷ []) split-atom-fwd) d) np) e

eq-same⁺ : Γ ⊩ Eval k r a x → Γ ⊩ Eval k r b x → Γ ⊩ Eval k r t v → Γ ⊩ Eval k r (CEq a b t e) v
eq-same⁺ {k = k} {r = r} {a = a} {x = x} {b = b} {t = t} {v = v} {e = e} d₁ d₂ d₃ =
  impE (impE (impE (inst _ (x ∷ v ∷ e ∷ t ∷ b ∷ a ∷ r ∷ k ∷ []) eq-same-fwd) d₁) d₂) d₃

eq-different⁺ :
  Γ ⊩ Eval k r a x → Γ ⊩ Eval k r b y → Γ ⊩ Imp (Equal x y) Bot → Γ ⊩ Eval k r e v
  → Γ ⊩ Eval k r (CEq a b t e) v
eq-different⁺ {k = k} {r = r} {a = a} {x = x} {b = b} {y = y} {e = e} {v = v} {t = t} d₁ d₂ ne d₃ =
  impE (impE (impE (impE (inst _ (y ∷ x ∷ v ∷ e ∷ t ∷ b ∷ a ∷ r ∷ k ∷ []) eq-different-fwd) d₁) d₂) ne) d₃

-- Code with one value, at every depth.

record Val (r c u : Tm 0) : Set where
  constructor val
  field
    only : ∀ {Δ k x} → Δ ⊩ Eval k r c x → Δ ⊩ Equal x u
    gives : ∀ {Δ k} → Δ ⊩ Eval k r c u

open Val public

here-val : Val (u ∙ r) (CVar Zero) u
here-val = val here⁻ here⁺

there-val : Val r (CVar c) x → Val (u ∙ r) (CVar (Succ c)) x
there-val V = val (λ d → only V (there⁻ d)) (there⁺ (gives V))

quote-val : Val r (CQuote t) t
quote-val = val quote⁻ quote⁺

pair-val : Val r a x → Val r b y → Val r (CPair a b) (x ∙ y)
pair-val A B =
  val (λ d → pair⁻ d λ _ _ → ≡trans (andE1 h0) (pair-eq (only A (andE1 (andE2 h0))) (only B (andE2 (andE2 h0)))))
    (pair⁺ (gives A) (gives B))

-- The variables of an environment.

nthᵉ : ℕ → Tm 0 → Tm 0
nthᵉ zero (u ∙ _) = u
nthᵉ (suc i) (_ ∙ r) = nthᵉ i r
nthᵉ _ _ = Nil

Has : ℕ → Tm 0 → Set
Has zero (_ ∙ _) = ⊤
Has (suc i) (_ ∙ r) = Has i r
Has _ _ = ⊥

look : ∀ i {r} {_ : Has i r} → Val r (CVar (embed (numeral i))) (nthᵉ i r)
look zero {u ∙ r} = here-val
look (suc i) {u ∙ r} {h} = there-val (look i {r} {h})
look zero {atom _} {()}
look zero {var _} {()}
look (suc i) {atom _} {()}
look (suc i) {var _} {()}

-- Unfolding, where the values are known.

split-pair⁻ : Γ ⊩ Eval k r (CSplit s a b) v → Val r s (x ∙ y) → Γ ⊩ Eval k (x ∙ y ∙ r) a v
split-pair⁻ {r = r} d S =
  split⁻ d
    (λ _ _ → eval-eq (refl′ _) (on (only S (andE1 h0))) (refl′ _) (refl′ _) (andE2 h0))
    (λ _ → botE (not-pair (andE1 (andE2 h0)) (only S (andE1 h0))))
  where
    on : Δ ⊩ Equal (a ∙ b) (c ∙ e) → Δ ⊩ Equal (a ∙ b ∙ r) (c ∙ e ∙ r)
    on d = pair-eq (pairInj1 d) (pair-eq (pairInj2 d) (refl′ r))

split-atom⁻ : Γ ⊩ Eval k r (CSplit s a b) v → Val r s u → Γ ⊩ instantiate u notPair → Γ ⊩ Eval k r b v
split-atom⁻ d S np =
  split⁻ d
    (λ _ _ → botE (not-pair (weak there np) (≡sym (only S (andE1 h0)))))
    (λ _ → andE2 (andE2 h0))

-- A split stuck on an atom.
split-strict⁻ :
  Γ ⊩ Eval k r (CSplit s a (atom "Stuck")) v
  → ((x y : Name) → And (Eval k r s (‵ x ∙ ‵ y)) (Eval k (‵ x ∙ ‵ y ∙ r) a v) ∷ Γ ⊩ G)
  → Γ ⊩ G
split-strict⁻ d go = split⁻ d go λ _ → botE (stuck⁻ (andE2 (andE2 h0)))

eq-same⁻ : Γ ⊩ Eval k r (CEq a b t e) v → Val r a x → Val r b x → Γ ⊩ Eval k r t v
eq-same⁻ d A B =
  eq⁻ d (λ _ → andE2 (andE2 h0))
    λ _ _ → botE (impE (andE1 (andE2 (andE2 h0))) (≡trans (only A (andE1 h0)) (≡sym (only B (andE1 (andE2 h0))))))

eq-different⁻ :
  Γ ⊩ Eval k r (CEq a b t e) v → Val r a x → Val r b y → Γ ⊩ Imp (Equal x y) Bot → Γ ⊩ Eval k r e v
eq-different⁻ d A B ne =
  eq⁻ d (λ _ → botE (impE (weak there ne) (≡trans (≡sym (only A (andE1 h0))) (only B (andE1 (andE2 h0))))))
    λ _ _ → andE2 (andE2 (andE2 h0))

-- Nil when the two are equal: they are.
same⁻ : Γ ⊩ Eval k r (CEq a b (CQuote Nil) (atom "Stuck")) v → Val r a x → Val r b y → Γ ⊩ Equal x y
same⁻ d A B =
  eq⁻ d (λ _ → ≡trans (≡sym (only A (andE1 h0))) (only B (andE1 (andE2 h0))))
    λ _ _ → botE (stuck⁻ (andE2 (andE2 (andE2 h0))))

-- The second when the first gives Nil.

and-then⁻ : Γ ⊩ Eval k r (CEq c (CQuote Nil) t (atom "Stuck")) v → Γ ⊩ And (Eval k r c Nil) (Eval k r t v)
and-then⁻ d =
  eq⁻ d (λ _ → andI (eval-eq (refl′ _) (refl′ _) (refl′ _) (quote⁻ (andE1 (andE2 h0))) (andE1 h0)) (andE2 (andE2 h0)))
    λ _ _ → botE (stuck⁻ (andE2 (andE2 (andE2 h0))))

and-then⁺ : Γ ⊩ Eval k r c Nil → Γ ⊩ Eval k r t v → Γ ⊩ Eval k r (CEq c (CQuote Nil) t e) v
and-then⁺ d e = eq-same⁺ d quote⁺ e

-- A closure called with itself and a question.

call⁻ :
  Γ ⊩ Eval k r (CApp f (CPair f (CPair (CQuote t) a))) v → Val r f (Clo Nil b) → Val r a w
  → ((j : Name) → Eval (‵ j) ((Clo Nil b ∙ (t ∙ w)) ∙ Nil) b v ∷ Γ ⊩ G) → Γ ⊩ G
call⁻ d F A go =
  app⁻ d λ j _ _ _ →
    cut (eval-eq (refl′ _)
           (pair-eq (only (pair-val F (pair-val quote-val A)) (andE1 (andE2 h0)))
             (pairInj1 (pairInj2 (only F (andE1 h0)))))
           (pairInj1 (pairInj2 (pairInj2 (only F (andE1 h0)))))
           (refl′ _) (andE2 (andE2 h0)))
      (weak (keep there) (go j))

call⁺ :
  Γ ⊩ Eval k ((Clo Nil b ∙ (t ∙ w)) ∙ Nil) b v → Val r f (Clo Nil b) → Val r a w
  → Γ ⊩ Eval (Succ k) r (CApp f (CPair f (CPair (CQuote t) a))) v
call⁺ d F A = app⁺ (gives F) (gives (pair-val F (pair-val quote-val A))) d
