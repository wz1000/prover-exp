{-# OPTIONS --safe #-}

module Shared.Kernel.Renaming where

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂) renaming (subst to transport)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Definition using (arity; unfold)
open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Names
open import Shared.Kernel.Parameters
open import Shared.Kernel.Rules
open import Shared.Kernel.Substitution using (subst-cong; subst-subst; binding-same; binding-other)
open import Shared.Kernel.Syntax

private
  variable
    n : ℕ
    x : Name
    g : Hyps
    m : Logic

module Rename (f : Name → Name) (injective : ∀ {x y} → f x ≡ f y → x ≡ y) where
  ρ : Var n → Tm n
  ρ (bound i) = var (bound i)
  ρ (free x) = var (free (f x))

  term : Tm n → Tm n
  term = sub ρ

  form : Fm n → Fm n
  form = subst ρ

  context : Hyps → Hyps
  context = map form

  lifted : (p : Fm (suc n)) → subst (under ρ) p ≡ form p
  lifted = subst-cong λ where
    (bound zero) → refl
    (bound (suc i)) → refl
    (free _) → refl

  private
    -- A common image determines the source, without a global inverse.
    data Term {n} : Tm n → Tm n → Set where
      lit : ∀ {s} → Term (atom s) (atom s)
      pair : ∀ {a b c d} → Term a c → Term b d → Term (a ∙ b) (c ∙ d)
      ix : ∀ {i} → Term (var (bound i)) (var (bound i))
      id′ : ∀ {x y} → f x ≡ y → Term (var (free x)) (var (free y))

    data Terms {n} : List (Tm n) → List (Tm n) → Set where
      nil : Terms [] []
      cons : ∀ {s t ss ts} → Term s t → Terms ss ts → Terms (s ∷ ss) (t ∷ ts)

    data Form : ∀ {n} → Fm n → Fm n → Set where
      eq : ∀ {n} {a b c d : Tm n} → Term a c → Term b d → Form (Equal a b) (Equal c d)
      pred : ∀ {n p} {a b : List (Tm n)} → Terms a b → Form (Atomic p a) (Atomic p b)
      bot : ∀ {n} → Form {n} Bot Bot
      both : ∀ {n} {a b c d : Fm n} → Form a c → Form b d → Form (And a b) (And c d)
      either : ∀ {n} {a b c d : Fm n} → Form a c → Form b d → Form (Or a b) (Or c d)
      implies : ∀ {n} {a b c d : Fm n} → Form a c → Form b d → Form (Imp a b) (Imp c d)
      all : ∀ {n} {a b : Fm (suc n)} → Form a b → Form (All a) (All b)
      some : ∀ {n} {a b : Fm (suc n)} → Form a b → Form (Ex a) (Ex b)

    imageᵗ : ∀ (t : Tm n) → Term t (term t)
    imageᵗ (atom _) = lit
    imageᵗ (a ∙ b) = pair (imageᵗ a) (imageᵗ b)
    imageᵗ (var (bound _)) = ix
    imageᵗ (var (free _)) = id′ refl

    images : ∀ (ts : List (Tm n)) → Terms ts (subs ρ ts)
    images [] = nil
    images (t ∷ ts) = cons (imageᵗ t) (images ts)

    image : ∀ (p : Fm n) → Form p (form p)
    image (Equal s t) = eq (imageᵗ s) (imageᵗ t)
    image (Atomic p ts) = pred (images ts)
    image Bot = bot
    image (And p q) = both (image p) (image q)
    image (Or p q) = either (image p) (image q)
    image (Imp p q) = implies (image p) (image q)
    image (All p) rewrite lifted p = all (image p)
    image (Ex p) rewrite lifted p = some (image p)

    uniqueᵗ : ∀ {a b c : Tm n} → Term a c → Term b c → a ≡ b
    uniqueᵗ lit lit = refl
    uniqueᵗ (pair a b) (pair c d) = cong₂ _∙_ (uniqueᵗ a c) (uniqueᵗ b d)
    uniqueᵗ ix ix = refl
    uniqueᵗ (id′ l) (id′ r) = cong (λ x → var (free x)) (injective (trans l (sym r)))

    uniques : ∀ {a b c : List (Tm n)} → Terms a c → Terms b c → a ≡ b
    uniques nil nil = refl
    uniques (cons a b) (cons c d) = cong₂ _∷_ (uniqueᵗ a c) (uniques b d)

    unique : ∀ {a b c : Fm n} → Form a c → Form b c → a ≡ b
    unique (eq a b) (eq c d) = cong₂ Equal (uniqueᵗ a c) (uniqueᵗ b d)
    unique (pred {p = p} ts) (pred us) = cong (Atomic p) (uniques ts us)
    unique bot bot = refl
    unique (both a b) (both c d) = cong₂ And (unique a c) (unique b d)
    unique (either a b) (either c d) = cong₂ Or (unique a c) (unique b d)
    unique (implies a b) (implies c d) = cong₂ Imp (unique a c) (unique b d)
    unique (all a) (all b) = cong All (unique a b)
    unique (some a) (some b) = cong Ex (unique a b)

  reflects : ∀ {a b : Fm n} → form a ≡ form b → a ≡ b
  reflects {a = a} {b} e = unique (image a) (transport (Form b) (sym e) (image b))

  private
    freshᵗ : ∀ {a b : Tm n} → Term a b → Freshᵗ x a → Freshᵗ (f x) b
    freshᵗ lit ok = ok
    freshᵗ (pair a b) (l , r) = freshᵗ a l , freshᵗ b r
    freshᵗ ix ok = ok
    freshᵗ (id′ refl) apart e = apart (injective e)

    freshˢ : ∀ {a b : List (Tm n)} → Terms a b → Freshˢ x a → Freshˢ (f x) b
    freshˢ nil ok = ok
    freshˢ (cons a b) (l , r) = freshᵗ a l , freshˢ b r

    keeps : ∀ {a b : Fm n} → Form a b → Fresh x a → Fresh (f x) b
    keeps (eq a b) (l , r) = freshᵗ a l , freshᵗ b r
    keeps (pred ts) ok = freshˢ ts ok
    keeps bot ok = ok
    keeps (both a b) (l , r) = keeps a l , keeps b r
    keeps (either a b) (l , r) = keeps a l , keeps b r
    keeps (implies a b) (l , r) = keeps a l , keeps b r
    keeps (all p) ok = keeps p ok
    keeps (some p) ok = keeps p ok

  fresh : (p : Fm n) → Fresh x p → Fresh (f x) (form p)
  fresh p = keeps (image p)

  fresh-context : Every (Fresh x) g → Every (Fresh (f x)) (context g)
  fresh-context [] = []
  fresh-context {g = p ∷ _} (h ∷ hs) = fresh p h ∷ fresh-context hs

  deletes : ∀ p g → context (delete p g) ≡ delete (form p) (context g)
  deletes p [] = refl
  deletes p (h ∷ g) with h ≟ᶠ p | form h ≟ᶠ form p
  ... | yes _ | yes _ = deletes p g
  ... | yes e | no n = ⊥-elim (n (cong form e))
  ... | no n | yes e = ⊥-elim (n (reflects e))
  ... | no _ | no _ = cong (form h ∷_) (deletes p g)

  binding-commutes : ∀ x p → form (abstract′ x p) ≡ abstract′ (f x) (form p)
  binding-commutes x p =
    trans (subst-subst (binding x) ρ p)
      (trans (subst-cong same p) (sym (subst-subst ρ (binding (f x)) p)))
    where
      same : ∀ v → term (binding x v) ≡ sub (binding (f x)) (ρ v)
      same (free y) with y ≟ⁿ x
      ... | yes refl = sym (binding-same (f x))
      ... | no apart = sym (binding-other (λ e → apart (injective e)))

  filling : ∀ (t : Tm n) p → form (instantiateWith t p) ≡ instantiateWith (term t) (form p)
  filling t p =
    trans (subst-subst (at t) ρ p)
      (trans (subst-cong same p) (sym (subst-subst ρ (at (term t)) p)))
    where
      same : ∀ v → term (at t v) ≡ sub (at (term t)) (ρ v)
      same (bound zero) = refl
      same (free _) = refl

  pairs : ∀ p → form (forPairs p) ≡ forPairs (form p)
  pairs p = cong All (cong All (trans (subst-cong twice body) combine))
    where
      twice : ∀ v → under (under (ρ {0})) v ≡ ρ v
      twice (bound zero) = refl
      twice (bound (suc zero)) = refl
      twice (free _) = refl

      l r : Tm 2
      l = var (bound (suc zero))
      r = var (bound zero)

      body = Imp (instantiateWith l p) (Imp (instantiateWith r p) (instantiateWith (l ∙ r) p))
      combine = cong₂ Imp (filling l p) (cong₂ Imp (filling r p) (filling (l ∙ r) p))

  private
    concludes : ∀ {p q} → p ≡ q → g ⊢[ m ] p → g ⊢[ m ] q
    concludes refl d = d

    assumes : ∀ {h p} → g ≡ h → g ⊢[ m ] p → h ⊢[ m ] p
    assumes refl d = d

    all-form : ∀ (p : Fm 1) → form (All p) ≡ All (form p)
    all-form p = cong All (lifted p)

    ex-form : ∀ (p : Fm 1) → form (Ex p) ≡ Ex (form p)
    ex-form p = cong Ex (lifted p)

    size : ∀ (ts : List (Tm 0)) → length (subs ρ ts) ≡ length ts
    size [] = refl
    size (_ ∷ ts) = cong suc (size ts)

    conflict : ∀ {s t} → Clashes s t → Clashes (term s) (term t)
    conflict (atoms ne) = atoms ne
    conflict atomPair = atomPair
    conflict pairAtom = pairAtom

  derive : ∀ {p} → g ⊢[ m ] p → context g ⊢[ m ] form p
  derive (assume p) = assume (form p)
  derive (impI {g = g} p d) rewrite deletes p g = impI (form p) (derive d)
  derive (impE {g = g} {d = h} a b) rewrite map-++ form g h = impE (derive a) (derive b)
  derive (andI {g = g} {d = h} a b) rewrite map-++ form g h = andI (derive a) (derive b)
  derive (andE1 d) = andE1 (derive d)
  derive (andE2 d) = andE2 (derive d)
  derive (orI1 d q) = orI1 (derive d) (form q)
  derive (orI2 p d) = orI2 (form p) (derive d)
  derive (orE {g = g} {p = p} {q = q} {d₁ = h} {d₂ = k} a b c)
    rewrite map-++ form g (delete p h ++ delete q k)
          | map-++ form (delete p h) (delete q k) | deletes p h | deletes q k =
    orE (derive a) (derive b) (derive c)
  derive (botE p d) = botE (form p) (derive d)
  derive (allI {p = p} x ok d) =
    concludes (sym (trans (all-form (abstract′ x p)) (cong All (binding-commutes x p))))
      (allI (f x) (fresh-context ok) (derive d))
  derive (allE t {q} d) =
    concludes (sym (filling t q)) (allE (term t) (concludes (all-form q) (derive d)))
  derive (exI q t d) =
    concludes (sym (ex-form q)) (exI (form q) (term t) (concludes (filling t q) (derive d)))
  derive (exE {g = g} {d = h} {r = r} x {q} a b fq fr fh)
    rewrite map-++ form g (delete (instantiate (var (free x)) q) h) =
    assumes (cong (context g ++_) (sym discharged))
      (exE (f x) (concludes (ex-form q) (derive a)) (derive b) (fresh q fq) (fresh r fr)
        (transport (Every (Fresh (f x))) discharged (fresh-context fh)))
    where
      discharged = trans (deletes (instantiate (var (free x)) q) h)
        (cong (λ p → delete p (context h)) (filling (var (free x)) q))
  derive (refl′ t) = refl′ (term t)
  derive (subst′ {g = g} {s = s} {t = t} {d = h} motive a b) rewrite map-++ form g h =
    concludes (sym (filling t motive))
      (subst′ (form motive) (derive a) (concludes (filling s motive) (derive b)))
  derive (pairInj1 d) = pairInj1 (derive d)
  derive (pairInj2 d) = pairInj2 (derive d)
  derive (clash d c) = clash (derive d) (conflict c)
  derive (eqDec s t) = eqDec (term s) (term t)
  derive (induct {g = g} {d = h} p a b) rewrite map-++ form g h =
    concludes (sym (all-form p))
      (induct (form p) (concludes (all-form (Imp notPair p)) (derive a)) (concludes (pairs p) (derive b)))
  derive (fold p ts ar d) =
    fold p (subs ρ ts) (trans (size ts) ar) (concludes (unfold-sub ρ p ts ar) (derive d))
  derive (unfold′ {predicate = p} {args = ts} d ar) =
    concludes (sym (unfold-sub ρ p ts ar)) (unfold′ (derive d) (trans (size ts) ar))
  derive (evalRun k env code {v} {depth} done)
    rewrite sub-embed (ρ {0}) (numeral depth) | sub-embed (ρ {0}) env
          | sub-embed (ρ {0}) code | sub-embed (ρ {0}) v = evalRun k env code done
  derive markov = markov

  private
    fixedᵗ : ∀ {s t : Tm n} → Term s t → (∀ x → Freshᵗ x s) → t ≡ s
    fixedᵗ lit _ = refl
    fixedᵗ ix _ = refl
    fixedᵗ (id′ {x} _) closed = ⊥-elim (closed x refl)
    fixedᵗ (pair a b) closed =
      cong₂ _∙_ (fixedᵗ a (λ x → proj₁ (closed x))) (fixedᵗ b (λ x → proj₂ (closed x)))

    fixedˢ : ∀ {s t : List (Tm n)} → Terms s t → (∀ x → Freshˢ x s) → t ≡ s
    fixedˢ nil _ = refl
    fixedˢ (cons a b) closed =
      cong₂ _∷_ (fixedᵗ a (λ x → proj₁ (closed x))) (fixedˢ b (λ x → proj₂ (closed x)))

    fixed : ∀ {p q : Fm n} → Form p q → (∀ x → Fresh x p) → q ≡ p
    fixed (eq a b) closed =
      cong₂ Equal (fixedᵗ a (λ x → proj₁ (closed x))) (fixedᵗ b (λ x → proj₂ (closed x)))
    fixed (pred {p = p} ts) closed = cong (Atomic p) (fixedˢ ts closed)
    fixed bot _ = refl
    fixed (both a b) closed =
      cong₂ And (fixed a (λ x → proj₁ (closed x))) (fixed b (λ x → proj₂ (closed x)))
    fixed (either a b) closed =
      cong₂ Or (fixed a (λ x → proj₁ (closed x))) (fixed b (λ x → proj₂ (closed x)))
    fixed (implies a b) closed =
      cong₂ Imp (fixed a (λ x → proj₁ (closed x))) (fixed b (λ x → proj₂ (closed x)))
    fixed (all p) closed = cong All (fixed p closed)
    fixed (some p) closed = cong Ex (fixed p closed)

  closed-form : ∀ (p : Fm n) → (∀ x → Fresh x p) → form p ≡ p
  closed-form p = fixed (image p)
