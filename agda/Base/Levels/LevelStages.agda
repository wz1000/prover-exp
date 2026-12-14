{-# OPTIONS --safe #-}

open import Data.Empty using (⊥)
open import Data.List using (List)
open import Relation.Nullary using (Dec)

open import Base.Levels.LevelFormulas as LevelFormulas using (Atom; Kind; stage)
import Shared.ProofTheory.Tait as T
open T using (Term)

-- An infinitary calculus in which the type predicates are read at
-- stages, and the predicative elimination of its cuts.
--
-- The atoms of the type predicates at a stage that are not decided are
-- the complex ones (given here as `Complex`). Such an atom at the stage
-- γ is folded from what its clauses (`clause`) say, read twice below γ:
-- once with what is assumed at no stage and what is concluded at δ₁, and
-- once with what is assumed at δ₁ + g and what is concluded at δ₂, for
-- some δ₁ + g ≤ δ₂ < γ, the gap g being 1 for types and 0 for members;
-- its negation is unfolded from the negation of that, for every such δ₁
-- and δ₂. Reading a clause twice is what lets a family of types be asked
-- for at the members of its domain read at the stage after the one at
-- which the domain was found to be a type; members are asked for at the
-- stage of their type, which is then strictly below theirs. Those two
-- rules are the only ones for complex atoms: there is no axiom for them.
--
-- A cut on a complex atom is then replaced by one on what it unfolds to,
-- which is of lower rank: the side that folds the atom is followed up to
-- where it was folded, and the side that unfolds its negation is
-- inverted. With that, `VeblenPredicative` eliminates the cuts.
module Base.Levels.LevelStages
  (Fact Fiction : Atom → List (Term 0) → Set)
  (never-both : ∀ {x ts} → Fact x ts → Fiction x ts → ⊥)
  (Complex : Kind → List (Term 0) → Set)
  (complex? : ∀ k ts → Dec (Complex k ts))
  (not-fact : ∀ {k γ ts} → Complex k ts → Fact (stage k γ) ts → ⊥)
  (not-fiction : ∀ {k γ ts} → Complex k ts → Fiction (stage k γ) ts → ⊥)
  (clause : Kind → List (Term 0) → T.Form 0)
  where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; ¬_)

open LevelFormulas hiding (Atom; Kind; stage)
open T using (_≟ᵀ_; _▸)
open import Shared.Kernel.Syntax as Syntax using (Tree; Pred)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; _≤_; ≤-refl; <⇒≤; ≤-<; <-≤)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; 𝟙; _⊕_; ω^⟨_⟩; ⊕-monoʳ; ≤⊕; ⊕≤; ω^-closed; ω^-mono; 𝟘≤)

Seq : Set
Seq = List (SForm 0)

-- How far above the stage at which a type is found its members are
-- asked for.
gap : Kind → O
gap type = 𝟙
gap member = 𝟘

-- Two stages below γ, the second at least the gap above the first.
record Pair (k : Kind) (γ : O) : Set where
  constructor pair
  field
    lower upper : O
    ordered : lower ⊕ gap k ≤ upper
    under : upper < γ

open Pair public

-- What a complex atom unfolds to, read below a stage.
unfolds-to : Kind → List (Term 0) → O → O → SForm 0
unfolds-to k ts δ₁ δ₂ = and (staged 𝟘 δ₁ (clause k ts)) (staged (δ₁ ⊕ gap k) δ₂ (clause k ts))

data Inference : Set where
  same : Term 0 → Inference
  apart : (s t : Term 0) → s ≢ t → Inference
  clash : Pred → List (Term 0) → Inference
  fact : (x : Atom) (ts : List (Term 0)) → Fact x ts → Inference
  fiction : (x : Atom) (ts : List (Term 0)) → Fiction x ts → Inference
  both left right : SForm 0 → SForm 0 → Inference
  every : SForm 1 → Inference
  some : SForm 1 → Tree → Inference
  fold : (k : Kind) (γ : O) (ts : List (Term 0)) → Complex k ts → Pair k γ → Inference
  unfold : (k : Kind) (γ : O) (ts : List (Term 0)) → Complex k ts → Inference

-- The formula an inference is applied to, and the other one an axiom
-- asks for.

principal : Inference → SForm 0
principal (same s) = eq s s
principal (apart s t _) = ne s t
principal (clash p ts) = pos (base p) ts
principal (fact x ts _) = pos x ts
principal (fiction x ts _) = neg x ts
principal (both A B) = and A B
principal (left A B) = or A B
principal (right A B) = or A B
principal (every A) = all A
principal (some A _) = ex A
principal (fold k γ ts _ _) = pos (stage k γ) ts
principal (unfold k γ ts _) = neg (stage k γ) ts

side : Inference → Seq
side (clash p ts) = neg (base p) ts ∷ []
side _ = []

-- The premises, and the formula each adds.

Premises : Inference → Set
Premises (both _ _) = Bool
Premises (left _ _) = ⊤
Premises (right _ _) = ⊤
Premises (every _) = Tree
Premises (some _ _) = ⊤
Premises (fold _ _ _ _ _) = ⊤
Premises (unfold k γ _ _) = Pair k γ
Premises _ = ⊥

added : ∀ i → Premises i → SForm 0
added (both A B) true = A
added (both A B) false = B
added (left A B) _ = A
added (right A B) _ = B
added (every A) t = A [ t ]ˢ
added (some A t) _ = A [ t ]ˢ
added (fold k γ ts _ P) _ = unfolds-to k ts (lower P) (upper P)
added (unfold k γ ts _) P = ~ unfolds-to k ts (lower P) (upper P)

record Rule (Γ : Seq) : Set where
  constructor by
  field
    inference : Inference
    at : principal inference ∈ Γ
    also : side inference ⊆ Γ

open Rule

Arity : ∀ {Γ} → Rule Γ → Set
Arity r = Premises (inference r)

premise : ∀ {Γ} (r : Rule Γ) → Arity r → Seq
premise {Γ} r j = added (inference r) j ∷ Γ

-- A cut is on a formula of each pair of duals: the one whose dual side
-- is followed when the cut is reduced.

data Oriented : SForm 0 → Set where
  equation : ∀ {s t} → Oriented (eq s t)
  inequation : ∀ {s t} → Oriented (ne s t)
  atomic : ∀ {p ts} → Oriented (pos (base p) ts)
  decided : ∀ {k γ ts} → ¬ Complex k ts → Oriented (pos (stage k γ) ts)
  unfolded : ∀ {k γ ts} → Complex k ts → Oriented (neg (stage k γ) ts)
  conjunction : ∀ {A B} → Oriented (and A B)
  universal : ∀ {A} → Oriented (all A)

orient : ∀ C → Oriented C ⊎ Oriented (~ C)
orient (eq s t) = inj₁ equation
orient (ne s t) = inj₁ inequation
orient (pos (base p) ts) = inj₁ atomic
orient (neg (base p) ts) = inj₂ atomic
orient (pos (stage k γ) ts) with complex? k ts
... | yes c = inj₂ (unfolded c)
... | no c = inj₁ (decided c)
orient (neg (stage k γ) ts) with complex? k ts
... | yes c = inj₁ (unfolded c)
... | no c = inj₂ (decided c)
orient (and A B) = inj₁ conjunction
orient (or A B) = inj₂ conjunction
orient (all A) = inj₁ universal
orient (ex A) = inj₂ universal

data Cut : O → Seq → Seq → Seq → Set where
  cutting : ∀ {Γ} C → Oriented C → Cut (srank C) (C ∷ Γ) (~ C ∷ Γ) Γ

open import Shared.ProofTheory.VeblenPredicative {Seq} Rule Arity premise Cut public

private
  variable
    Γ Δ Λ : Seq
    A B C L : SForm 0
    α β ρ σ : O

  keep : Γ ⊆ Δ → A ∷ Γ ⊆ A ∷ Δ
  keep s (here e) = here e
  keep s (there m) = there (s m)

  shift : Γ ⊆ C ∷ Δ → A ∷ Γ ⊆ C ∷ A ∷ Δ
  shift s (here e) = there (here e)
  shift s (there m) with s m
  ... | here e = here e
  ... | there m′ = there (there m′)

  swap : A ∷ B ∷ Δ ⊆ B ∷ A ∷ Δ
  swap (here e) = there (here e)
  swap (there (here e)) = here e
  swap (there (there m)) = there (there m)

  twice : A ∷ A ∷ Δ ⊆ A ∷ Δ
  twice (here e) = here e
  twice (there m) = m

  into : Γ ⊆ Λ → Γ ⊆ A ∷ Λ
  into g m = there (g m)

  with-head : A ∈ Λ → Γ ⊆ Λ → A ∷ Γ ⊆ Λ
  with-head a g (here refl) = a
  with-head a g (there m) = g m

  raise : α ≤ β → ⊢[ α , ρ ] Γ → ⊢[ β , ρ ] Γ
  raise p = weaken p ≤-refl

  -- The side formula of an axiom is the negation of an atom of the logic.
  sideways : ∀ i → (∀ {p ts} → neg (base p) ts ≢ C) → side i ⊆ Γ → Γ ⊆ C ∷ Δ → side i ⊆ Δ
  sideways (clash p ts) nb a s (here refl) with s (a (here refl))
  ... | here e = ⊥-elim (nb e)
  ... | there m = m
  sideways (clash p ts) nb a s (there ())

  side-or : ∀ i → side i ⊆ Γ → Γ ⊆ C ∷ Δ → (side i ⊆ Δ) ⊎ (C ∈ side i)
  side-or (clash p ts) a s with s (a (here refl))
  ... | here e = inj₂ (here (sym e))
  ... | there m = inj₁ λ { (here refl) → m ; (there ()) }
  side-or (same _) a s = inj₁ λ ()
  side-or (apart _ _ _) a s = inj₁ λ ()
  side-or (fact _ _ _) a s = inj₁ λ ()
  side-or (fiction _ _ _) a s = inj₁ λ ()
  side-or (both _ _) a s = inj₁ λ ()
  side-or (left _ _) a s = inj₁ λ ()
  side-or (right _ _) a s = inj₁ λ ()
  side-or (every _) a s = inj₁ λ ()
  side-or (some _ _) a s = inj₁ λ ()
  side-or (fold _ _ _ _ _) a s = inj₁ λ ()
  side-or (unfold _ _ _ _) a s = inj₁ λ ()

-- Which inferences apply to a formula of a given form.

data AtAnd (A B : SForm 0) : Inference → Set where
  by-both : AtAnd A B (both A B)

at-and : ∀ i → principal i ≡ and A B → AtAnd A B i
at-and (both _ _) refl = by-both
at-and (same _) ()
at-and (apart _ _ _) ()
at-and (clash _ _) ()
at-and (fact _ _ _) ()
at-and (fiction _ _ _) ()
at-and (left _ _) ()
at-and (right _ _) ()
at-and (every _) ()
at-and (some _ _) ()
at-and (fold _ _ _ _ _) ()
at-and (unfold _ _ _ _) ()

data AtOr (A B : SForm 0) : Inference → Set where
  by-left : AtOr A B (left A B)
  by-right : AtOr A B (right A B)

at-or : ∀ i → principal i ≡ or A B → AtOr A B i
at-or (left _ _) refl = by-left
at-or (right _ _) refl = by-right
at-or (same _) ()
at-or (apart _ _ _) ()
at-or (clash _ _) ()
at-or (fact _ _ _) ()
at-or (fiction _ _ _) ()
at-or (both _ _) ()
at-or (every _) ()
at-or (some _ _) ()
at-or (fold _ _ _ _ _) ()
at-or (unfold _ _ _ _) ()

data AtAll (A : SForm 1) : Inference → Set where
  by-every : AtAll A (every A)

at-all : ∀ i {A} → principal i ≡ all A → AtAll A i
at-all (every _) refl = by-every
at-all (same _) ()
at-all (apart _ _ _) ()
at-all (clash _ _) ()
at-all (fact _ _ _) ()
at-all (fiction _ _ _) ()
at-all (both _ _) ()
at-all (left _ _) ()
at-all (right _ _) ()
at-all (some _ _) ()
at-all (fold _ _ _ _ _) ()
at-all (unfold _ _ _ _) ()

data AtEx (A : SForm 1) : Inference → Set where
  by-some : ∀ t → AtEx A (some A t)

at-ex : ∀ i {A} → principal i ≡ ex A → AtEx A i
at-ex (some _ t) refl = by-some t
at-ex (same _) ()
at-ex (apart _ _ _) ()
at-ex (clash _ _) ()
at-ex (fact _ _ _) ()
at-ex (fiction _ _ _) ()
at-ex (both _ _) ()
at-ex (left _ _) ()
at-ex (right _ _) ()
at-ex (every _) ()
at-ex (fold _ _ _ _ _) ()
at-ex (unfold _ _ _ _) ()

data AtPos : Atom → List (Term 0) → Inference → Set where
  by-fact : ∀ {x ts} (f : Fact x ts) → AtPos x ts (fact x ts f)
  by-clash : ∀ {p ts} → AtPos (base p) ts (clash p ts)
  by-fold : ∀ {k γ ts} (c : Complex k ts) (P : Pair k γ) → AtPos (stage k γ) ts (fold k γ ts c P)

at-pos : ∀ i {x ts} → principal i ≡ pos x ts → AtPos x ts i
at-pos (fact _ _ f) refl = by-fact f
at-pos (clash _ _) refl = by-clash
at-pos (fold _ _ _ c P) refl = by-fold c P
at-pos (same _) ()
at-pos (apart _ _ _) ()
at-pos (fiction _ _ _) ()
at-pos (both _ _) ()
at-pos (left _ _) ()
at-pos (right _ _) ()
at-pos (every _) ()
at-pos (some _ _) ()
at-pos (unfold _ _ _ _) ()

data AtNeg : Atom → List (Term 0) → Inference → Set where
  by-fiction : ∀ {x ts} (f : Fiction x ts) → AtNeg x ts (fiction x ts f)
  by-unfold : ∀ {k γ ts} (c : Complex k ts) → AtNeg (stage k γ) ts (unfold k γ ts c)

at-neg : ∀ i {x ts} → principal i ≡ neg x ts → AtNeg x ts i
at-neg (fiction _ _ f) refl = by-fiction f
at-neg (unfold _ _ _ c) refl = by-unfold c
at-neg (same _) ()
at-neg (apart _ _ _) ()
at-neg (clash _ _) ()
at-neg (fact _ _ _) ()
at-neg (both _ _) ()
at-neg (left _ _) ()
at-neg (right _ _) ()
at-neg (every _) ()
at-neg (some _ _) ()
at-neg (fold _ _ _ _ _) ()

data AtSide : SForm 0 → Inference → Set where
  by-clash-side : ∀ {p ts} → AtSide (neg (base p) ts) (clash p ts)

at-side : ∀ i → C ∈ side i → AtSide C i
at-side (clash p ts) (here refl) = by-clash-side
at-side (clash p ts) (there ())

-- More formulas in the sequent.
wk : Γ ⊆ Δ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ ] Δ
wk s (rule (by i m a) h hs ds) = rule (by i (s m) (λ x → s (a x))) h hs (λ j → wk (keep s) (ds j))
wk s (cut (cutting C o) q a₀ a₁ d₀ d₁) = cut (cutting C o) q a₀ a₁ (wk (keep s) d₀) (wk (keep s) d₁)

-- A cut on a formula or on its dual, whichever is oriented.
cut′ :
  ∀ {α₀ α₁} C → srank C < ρ → α₀ < α → α₁ < α → ⊢[ α₀ , ρ ] C ∷ Γ → ⊢[ α₁ , ρ ] ~ C ∷ Γ → ⊢[ α , ρ ] Γ
cut′ C r a₀ a₁ d₀ d₁ with orient C
... | inj₁ o = cut (cutting C o) r a₀ a₁ d₀ d₁
... | inj₂ o =
  cut (cutting (~ C) o) (subst (_< _) (sym (srank-~ C)) r) a₁ a₀ d₁
    (subst (λ D → ⊢[ _ , _ ] D ∷ _) (sym (~~ C)) d₀)

-- Inversion: the formula a rule would be applied to, replaced by what it
-- asks for, at no greater height and with no greater cuts.

and-inv₁ : Γ ⊆ and A B ∷ Δ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ ] A ∷ Δ
and-inv₁ s (rule (by i m a) h hs ds) with s m
... | there n =
  rule (by i (there n) (λ x → there (sideways i (λ ()) a s x))) h hs λ j → wk swap (and-inv₁ (shift s) (ds j))
... | here e with at-and i e
...   | by-both = raise (<⇒≤ (hs true)) (wk twice (and-inv₁ (shift s) (ds true)))
and-inv₁ s (cut (cutting C o) q a₀ a₁ d₀ d₁) =
  cut (cutting C o) q a₀ a₁ (wk swap (and-inv₁ (shift s) d₀)) (wk swap (and-inv₁ (shift s) d₁))

and-inv₂ : Γ ⊆ and A B ∷ Δ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ ] B ∷ Δ
and-inv₂ s (rule (by i m a) h hs ds) with s m
... | there n =
  rule (by i (there n) (λ x → there (sideways i (λ ()) a s x))) h hs λ j → wk swap (and-inv₂ (shift s) (ds j))
... | here e with at-and i e
...   | by-both = raise (<⇒≤ (hs false)) (wk twice (and-inv₂ (shift s) (ds false)))
and-inv₂ s (cut (cutting C o) q a₀ a₁ d₀ d₁) =
  cut (cutting C o) q a₀ a₁ (wk swap (and-inv₂ (shift s) d₀)) (wk swap (and-inv₂ (shift s) d₁))

private
  under₂ : A ∷ B ∷ C ∷ Δ ⊆ C ∷ A ∷ B ∷ Δ
  under₂ (here e) = there (here e)
  under₂ (there (here e)) = there (there (here e))
  under₂ (there (there (here e))) = here e
  under₂ (there (there (there m))) = there (there (there m))

  dropˡ : A ∷ B ∷ A ∷ Δ ⊆ A ∷ B ∷ Δ
  dropˡ (here e) = here e
  dropˡ (there (here e)) = there (here e)
  dropˡ (there (there (here e))) = here e
  dropˡ (there (there (there m))) = there (there m)

  dropʳ : A ∷ B ∷ B ∷ Δ ⊆ A ∷ B ∷ Δ
  dropʳ (here e) = here e
  dropʳ (there (here e)) = there (here e)
  dropʳ (there (there (here e))) = there (here e)
  dropʳ (there (there (there m))) = there (there m)

or-inv : Γ ⊆ or A B ∷ Δ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ ] A ∷ B ∷ Δ
or-inv s (rule (by i m a) h hs ds) with s m
... | there n =
  rule (by i (there (there n)) (λ x → there (there (sideways i (λ ()) a s x)))) h hs λ j →
    wk under₂ (or-inv (shift s) (ds j))
... | here e with at-or i e
...   | by-left = raise (<⇒≤ (hs tt)) (wk dropˡ (or-inv (shift s) (ds tt)))
...   | by-right = raise (<⇒≤ (hs tt)) (wk dropʳ (or-inv (shift s) (ds tt)))
or-inv s (cut (cutting C o) q a₀ a₁ d₀ d₁) =
  cut (cutting C o) q a₀ a₁ (wk under₂ (or-inv (shift s) d₀)) (wk under₂ (or-inv (shift s) d₁))

all-inv : ∀ {A} → Γ ⊆ all A ∷ Δ → ⊢[ α , ρ ] Γ → ∀ u → ⊢[ α , ρ ] A [ u ]ˢ ∷ Δ
all-inv s (rule (by i m a) h hs ds) u with s m
... | there n =
  rule (by i (there n) (λ x → there (sideways i (λ ()) a s x))) h hs λ j → wk swap (all-inv (shift s) (ds j) u)
... | here e with at-all i e
...   | by-every = raise (<⇒≤ (hs u)) (wk twice (all-inv (shift s) (ds u) u))
all-inv s (cut (cutting C o) q a₀ a₁ d₀ d₁) u =
  cut (cutting C o) q a₀ a₁ (wk swap (all-inv (shift s) d₀ u)) (wk swap (all-inv (shift s) d₁ u))

unfold-inv :
  ∀ {k γ ts} → Complex k ts → (P : Pair k γ) → Γ ⊆ neg (stage k γ) ts ∷ Δ → ⊢[ α , ρ ] Γ
  → ⊢[ α , ρ ] ~ unfolds-to k ts (lower P) (upper P) ∷ Δ
unfold-inv c P s (rule (by i m a) h hs ds) with s m
... | there n =
  rule (by i (there n) (λ x → there (sideways i (λ ()) a s x))) h hs λ j → wk swap (unfold-inv c P (shift s) (ds j))
... | here e with at-neg i e
...   | by-fiction f = ⊥-elim (not-fiction c f)
...   | by-unfold _ = raise (<⇒≤ (hs P)) (wk twice (unfold-inv c P (shift s) (ds P)))
unfold-inv c P s (cut (cutting C o) q a₀ a₁ d₀ d₁) =
  cut (cutting C o) q a₀ a₁ (wk swap (unfold-inv c P (shift s) d₀)) (wk swap (unfold-inv c P (shift s) d₁))

-- The literals that are false, which can be left out.

data Wrong : SForm 0 → Set where
  false-eq : ∀ {s t} → s ≢ t → Wrong (eq s t)
  false-ne : ∀ {s} → Wrong (ne s s)
  false-pos : ∀ {x ts} → Fiction x ts → Wrong (pos x ts)
  false-neg : ∀ {x ts} → Fact x ts → Wrong (neg x ts)

data AtEq : Term 0 → Term 0 → Inference → Set where
  by-same : ∀ {s} → AtEq s s (same s)

at-eq : ∀ i {s t} → principal i ≡ eq s t → AtEq s t i
at-eq (same _) refl = by-same
at-eq (apart _ _ _) ()
at-eq (clash _ _) ()
at-eq (fact _ _ _) ()
at-eq (fiction _ _ _) ()
at-eq (both _ _) ()
at-eq (left _ _) ()
at-eq (right _ _) ()
at-eq (every _) ()
at-eq (some _ _) ()
at-eq (fold _ _ _ _ _) ()
at-eq (unfold _ _ _ _) ()

data AtNe : Term 0 → Term 0 → Inference → Set where
  by-apart : ∀ {s t} (n : s ≢ t) → AtNe s t (apart s t n)

at-ne : ∀ i {s t} → principal i ≡ ne s t → AtNe s t i
at-ne (apart _ _ n) refl = by-apart n
at-ne (same _) ()
at-ne (clash _ _) ()
at-ne (fact _ _ _) ()
at-ne (fiction _ _ _) ()
at-ne (both _ _) ()
at-ne (left _ _) ()
at-ne (right _ _) ()
at-ne (every _) ()
at-ne (some _ _) ()
at-ne (fold _ _ _ _ _) ()
at-ne (unfold _ _ _ _) ()

private
  drop-at : Wrong L → ∀ i → principal i ≡ L → side i ⊆ Γ → Γ ⊆ L ∷ Δ → ⊢[ α , ρ ] Δ
  drop-at (false-eq n) i e a s with at-eq i e
  ... | by-same = ⊥-elim (n refl)
  drop-at false-ne i e a s with at-ne i e
  ... | by-apart n = ⊥-elim (n refl)
  drop-at (false-pos f) i e a s with at-pos i e
  ... | by-fact f′ = ⊥-elim (never-both f′ f)
  ... | by-fold c _ = ⊥-elim (not-fiction c f)
  ... | by-clash {p} {ts} with s (a (here refl))
  ...   | here ()
  ...   | there n = rule (by (fiction (base p) ts f) n (λ ())) (λ ()) (λ ()) (λ ())
  drop-at (false-neg f) i e a s with at-neg i e
  ... | by-fiction f′ = ⊥-elim (never-both f f′)
  ... | by-unfold c = ⊥-elim (not-fact c f)

  drop-side : Wrong L → ∀ i → L ∈ side i → principal i ∈ Δ → ⊢[ α , ρ ] Δ
  drop-side w i l n with at-side i l
  drop-side (false-neg f) (clash p ts) l n | by-clash-side = rule (by (fact (base p) ts f) n (λ ())) (λ ()) (λ ()) (λ ())

drop : Wrong L → Γ ⊆ L ∷ Δ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ ] Δ
drop w s (rule (by i m a) h hs ds) with s m
... | here e = drop-at w i e a s
... | there n with side-or i a s
...   | inj₁ a′ = rule (by i n a′) h hs λ j → drop w (shift s) (ds j)
...   | inj₂ l = drop-side w i l n
drop w s (cut (cutting C o) q a₀ a₁ d₀ d₁) = cut (cutting C o) q a₀ a₁ (drop w (shift s) d₀) (drop w (shift s) d₁)

-- What a complex atom unfolds to is of lower rank.
unfolds-to-below : ∀ k ts {γ} (P : Pair k γ) → srank (unfolds-to k ts (lower P) (upper P)) < ω^⟨ γ ⟩
unfolds-to-below k ts {γ} (pair δ₁ δ₂ o u) =
  ω^-closed {γ = γ} (⊔-below (staged-below (clause k ts) 𝟘<γ δ₁<γ) (staged-below (clause k ts) above<γ u))
    (ω^-mono 𝟘<γ)
  where
    𝟘<γ : 𝟘 < γ
    𝟘<γ = ≤-< 𝟘≤ u
    above<γ : δ₁ ⊕ gap k < γ
    above<γ = ≤-< o u
    δ₁<γ : δ₁ < γ
    δ₁<γ = ≤-< (≤⊕ δ₁ (gap k)) above<γ

-- The reduction of a cut: the side of the dual of the oriented formula is
-- followed, and the other inverted, or left out where it is false.

private
  above : ∀ α {β β′} → β′ < β → α < α ⊕ β
  above α {β′ = β′} p = ≤-< (≤⊕ α β′) (⊕-monoʳ α p)

  -- The cut formula a conjunction.
  and-reduce :
    ∀ {α β} → srank A < σ → srank B < σ → ⊢[ α , σ ] and A B ∷ Γ → Γ ⊆ Λ
    → Δ ⊆ or (~ A) (~ B) ∷ Λ → ⊢[ β , σ ] Δ → ⊢[ α ⊕ β , σ ] Λ
  and-reduce {α = α} ra rb d g s (rule (by i m a) h hs ds) with s m
  ... | there n =
    rule (by i n (sideways i (λ ()) a s)) (λ j → α ⊕ h j) (λ j → ⊕-monoʳ α (hs j)) λ j →
      and-reduce ra rb d (into g) (shift s) (ds j)
  ... | here e with at-or i e
  ...   | by-left =
    cut′ _ ra (above α (hs tt)) (⊕-monoʳ α (hs tt)) (wk (keep g) (and-inv₁ (λ x → x) d))
      (and-reduce ra rb d (into g) (shift s) (ds tt))
  ...   | by-right =
    cut′ _ rb (above α (hs tt)) (⊕-monoʳ α (hs tt)) (wk (keep g) (and-inv₂ (λ x → x) d))
      (and-reduce ra rb d (into g) (shift s) (ds tt))
  and-reduce {α = α} ra rb d g s (cut (cutting C o) q a₀ a₁ e₀ e₁) =
    cut (cutting C o) q (⊕-monoʳ α a₀) (⊕-monoʳ α a₁)
      (and-reduce ra rb d (into g) (shift s) e₀) (and-reduce ra rb d (into g) (shift s) e₁)

  -- The cut formula a universal.
  all-reduce :
    ∀ {α β A} → srank A ⊕ 𝟙 ≤ σ → ⊢[ α , σ ] all A ∷ Γ → Γ ⊆ Λ
    → Δ ⊆ ex (~ A) ∷ Λ → ⊢[ β , σ ] Δ → ⊢[ α ⊕ β , σ ] Λ
  all-reduce {α = α} r d g s (rule (by i m a) h hs ds) with s m
  ... | there n =
    rule (by i n (sideways i (λ ()) a s)) (λ j → α ⊕ h j) (λ j → ⊕-monoʳ α (hs j)) λ j →
      all-reduce r d (into g) (shift s) (ds j)
  all-reduce {α = α} {A = A} r d g s (rule (by i m a) h hs ds) | here e with at-ex i e
  ... | by-some t =
    cut′ (A [ t ]ˢ) (<-≤ (part-instance A t) r) (above α (hs tt)) (⊕-monoʳ α (hs tt))
      (wk (keep g) (all-inv (λ x → x) d t))
      (subst (λ D → ⊢[ _ , _ ] D ∷ _) (~-subˢ (t ▸) A) (all-reduce r d (into g) (shift s) (ds tt)))
  all-reduce {α = α} r d g s (cut (cutting C o) q a₀ a₁ e₀ e₁) =
    cut (cutting C o) q (⊕-monoʳ α a₀) (⊕-monoʳ α a₁)
      (all-reduce r d (into g) (shift s) e₀) (all-reduce r d (into g) (shift s) e₁)

  -- The cut formula an atom whose negation is not unfolded: where the
  -- negation is an axiom, the derivation of the atom; where it is a
  -- fiction, that derivation with the atom left out.
  atom-reduce :
    ∀ {α β x ts} → (∀ {k γ} → x ≡ stage k γ → ¬ Complex k ts) → ⊢[ α , σ ] pos x ts ∷ Γ → Γ ⊆ Λ
    → Δ ⊆ neg x ts ∷ Λ → ⊢[ β , σ ] Δ → ⊢[ α ⊕ β , σ ] Λ
  atom-reduce {α = α} {β} nc d g s (rule (by i m a) h hs ds) with s m
  ... | here e with at-neg i e
  ...   | by-fiction f = raise (≤⊕ α β) (wk g (drop (false-pos f) (λ x → x) d))
  ...   | by-unfold c = ⊥-elim (nc refl c)
  atom-reduce {α = α} {β} nc d g s (rule (by i m a) h hs ds) | there n with side-or i a s
  ... | inj₁ a′ =
    rule (by i n a′) (λ j → α ⊕ h j) (λ j → ⊕-monoʳ α (hs j)) λ j → atom-reduce nc d (into g) (shift s) (ds j)
  ... | inj₂ l with at-side i l
  ...   | by-clash-side = raise (≤⊕ α β) (wk (with-head n g) d)
  atom-reduce {α = α} nc d g s (cut (cutting C o) q a₀ a₁ e₀ e₁) =
    cut (cutting C o) q (⊕-monoʳ α a₀) (⊕-monoʳ α a₁)
      (atom-reduce nc d (into g) (shift s) e₀) (atom-reduce nc d (into g) (shift s) e₁)

  -- The cut formula the negation of a complex atom: the atom followed up
  -- to where it was folded, and its negation unfolded there.
  stage-reduce :
    ∀ {α β k γ ts} → Complex k ts → ⊢[ α , ω^⟨ γ ⟩ ] neg (stage k γ) ts ∷ Γ → Γ ⊆ Λ
    → Δ ⊆ pos (stage k γ) ts ∷ Λ → ⊢[ β , ω^⟨ γ ⟩ ] Δ → ⊢[ α ⊕ β , ω^⟨ γ ⟩ ] Λ
  stage-reduce {α = α} c d g s (rule (by i m a) h hs ds) with s m
  ... | there n =
    rule (by i n (sideways i (λ ()) a s)) (λ j → α ⊕ h j) (λ j → ⊕-monoʳ α (hs j)) λ j →
      stage-reduce c d (into g) (shift s) (ds j)
  ... | here e with at-pos i e
  ...   | by-fact f = ⊥-elim (not-fact c f)
  ...   | by-fold {k} {γ} {ts} _ P =
    cut′ (unfolds-to k ts (lower P) (upper P)) (unfolds-to-below k ts P) (⊕-monoʳ α (hs tt)) (above α (hs tt))
      (stage-reduce c d (into g) (shift s) (ds tt))
      (wk (keep g) (unfold-inv c P (λ x → x) d))
  stage-reduce {α = α} c d g s (cut (cutting C o) q a₀ a₁ e₀ e₁) =
    cut (cutting C o) q (⊕-monoʳ α a₀) (⊕-monoʳ α a₁)
      (stage-reduce c d (into g) (shift s) e₀) (stage-reduce c d (into g) (shift s) e₁)

-- A cut of rank σ on derivations whose cuts are below σ, replaced by a
-- derivation whose cuts are below σ, of the height of the sum of theirs.
reduce : ∀ {σ α₀ α₁ s₀ s₁ s} → Cut σ s₀ s₁ s → ⊢[ α₀ , σ ] s₀ → ⊢[ α₁ , σ ] s₁ → ⊢[ α₀ ⊕ α₁ , σ ] s
reduce {α₀ = α₀} {α₁} (cutting (eq u v) equation) d e with u ≟ᵀ v
... | yes refl = raise (⊕≤ α₀ α₁) (drop false-ne (λ x → x) e)
... | no n = raise (≤⊕ α₀ α₁) (drop (false-eq n) (λ x → x) d)
reduce {α₀ = α₀} {α₁} (cutting (ne u v) inequation) d e with u ≟ᵀ v
... | yes refl = raise (≤⊕ α₀ α₁) (drop false-ne (λ x → x) d)
... | no n = raise (⊕≤ α₀ α₁) (drop (false-eq n) (λ x → x) e)
reduce (cutting (pos (base p) ts) atomic) d e = atom-reduce (λ ()) d (λ x → x) (λ x → x) e
reduce (cutting (pos (stage k γ) ts) (decided nc)) d e = atom-reduce (λ { refl → nc }) d (λ x → x) (λ x → x) e
reduce (cutting (neg (stage k γ) ts) (unfolded c)) d e = stage-reduce c d (λ x → x) (λ x → x) e
reduce (cutting (and A B) conjunction) d e = and-reduce (part-left A B) (part-right A B) d (λ x → x) (λ x → x) e
reduce (cutting (all A) universal) d e = all-reduce ≤-refl d (λ x → x) (λ x → x) e

-- So the cuts of ranks from β up to β ⊕ ω^ρ go, the height α becoming
-- φ(ρ, α).
open Elimination reduce public using (first; elim)
