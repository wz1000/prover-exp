{-# OPTIONS --safe #-}

-- Cut elimination in the infinitary calculus.
--
-- A cut on a formula of the greatest rank is replaced by cuts on its
-- parts: the side where the formula is a conjunction or a universal is
-- inverted, and the other side is followed up to where the dual was
-- introduced. A cut on an equation leaves out the false side; a cut on a
-- predicate atom puts the one derivation where the other used the atom
-- in an axiom, or leaves the atom out where it is decided false. Every cut of the greatest rank goes at once, at the price
-- of raising the height from α to ω^α; doing that once for each rank
-- leaves no cut, at a height below a tower of ω's on the first height.
module Shared.ProofTheory.CutElimination where

open import Data.List using (_∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s) renaming (_<_ to _<ⁿ_; _≤_ to _≤ⁿ_)
import Data.Nat.Properties as ℕₚ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; _≤_; _⊕_; ω^⟨_⟩; ≤-<; ≤⊕; ⊕≤; ⊕-monoʳ; ω^-mono; ω^-sum; <⇒≤)
open import Shared.ProofTheory.Tait as Tait

private
  variable
    T : Atoms
    ρ : ℕ
    Γ Δ Λ : Seq
    A B : Form 0

  above : ∀ α {β β′} → β′ < β → α < α ⊕ β
  above α {β′ = β′} p = ≤-< (≤⊕ α β′) (⊕-monoʳ α p)

  into : Γ ⊆ Λ → Γ ⊆ A ∷ Λ
  into g m = there (g m)

  with-head : A ∈ Λ → Γ ⊆ Λ → A ∷ Γ ⊆ Λ
  with-head a g (here refl) = a
  with-head a g (there m) = g m

  first-part : ∀ {x y} → suc (x ⊔ y) ≤ⁿ ρ → x <ⁿ ρ
  first-part r = ℕₚ.≤-trans (s≤s (ℕₚ.m≤m⊔n _ _)) r

  second-part : ∀ {x y} → suc (x ⊔ y) ≤ⁿ ρ → y <ⁿ ρ
  second-part r = ℕₚ.≤-trans (s≤s (ℕₚ.m≤n⊔m _ _)) r

  instance-part : ∀ (A : Form 1) t → suc (rank A) ≤ⁿ ρ → rank (A [ t ]) <ⁿ ρ
  instance-part A t r = subst (λ k → suc k ≤ⁿ _) (sym (rank-sub (t ▸) A)) r

-- The cut formula a conjunction: its dual followed up.
and-reduce :
  ∀ {α β} → rank (and A B) ≤ⁿ ρ → T ⊢[ α ∣ ρ ] and A B ∷ Γ → Γ ⊆ Λ
  → Δ ⊆ or (~ A) (~ B) ∷ Λ → T ⊢[ β ∣ ρ ] Δ → T ⊢[ α ⊕ β ∣ ρ ] Λ
and-reduce r d g s (same m) = same (other (s m) λ ())
and-reduce r d g s (apart x m) = apart x (other (s m) λ ())
and-reduce r d g s (clash m m′) = clash (other (s m) λ ()) (other (s m′) λ ())
and-reduce r d g s (fact m x) = fact (other (s m) λ ()) x
and-reduce r d g s (fiction m x) = fiction (other (s m) λ ()) x
and-reduce {α = α} r d g s (both m p e p′ f) =
  both (other (s m) λ ())
    (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e) (⊕-monoʳ α p′) (and-reduce r d (into g) (shift s) f)
and-reduce {α = α} r d g s (left m p e) with s m
... | here refl =
  cut _ (first-part r) (above α p) (weaken (keep g) (and-inv₁ (λ m → m) d))
    (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e)
... | there n = left n (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e)
and-reduce {α = α} r d g s (right m p e) with s m
... | here refl =
  cut _ (second-part r) (above α p) (weaken (keep g) (and-inv₂ (λ m → m) d))
    (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e)
... | there n = right n (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e)
and-reduce {α = α} r d g s (every m β p e) =
  every (other (s m) λ ()) (λ t → α ⊕ β t) (λ t → ⊕-monoʳ α (p t)) λ t →
    and-reduce r d (into g) (shift s) (e t)
and-reduce {α = α} r d g s (some m t p e) =
  some (other (s m) λ ()) t (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e)
and-reduce {α = α} r d g s (cut C r′ p e p′ f) =
  cut C r′ (⊕-monoʳ α p) (and-reduce r d (into g) (shift s) e) (⊕-monoʳ α p′) (and-reduce r d (into g) (shift s) f)

-- The cut formula a universal: its dual followed up.
all-reduce :
  ∀ {α β} {A : Form 1} → rank (all A) ≤ⁿ ρ → T ⊢[ α ∣ ρ ] all A ∷ Γ → Γ ⊆ Λ
  → Δ ⊆ ex (~ A) ∷ Λ → T ⊢[ β ∣ ρ ] Δ → T ⊢[ α ⊕ β ∣ ρ ] Λ
all-reduce r d g s (same m) = same (other (s m) λ ())
all-reduce r d g s (apart x m) = apart x (other (s m) λ ())
all-reduce r d g s (clash m m′) = clash (other (s m) λ ()) (other (s m′) λ ())
all-reduce r d g s (fact m x) = fact (other (s m) λ ()) x
all-reduce r d g s (fiction m x) = fiction (other (s m) λ ()) x
all-reduce {α = α} r d g s (both m p e p′ f) =
  both (other (s m) λ ())
    (⊕-monoʳ α p) (all-reduce r d (into g) (shift s) e) (⊕-monoʳ α p′) (all-reduce r d (into g) (shift s) f)
all-reduce {α = α} r d g s (left m p e) =
  left (other (s m) λ ()) (⊕-monoʳ α p) (all-reduce r d (into g) (shift s) e)
all-reduce {α = α} r d g s (right m p e) =
  right (other (s m) λ ()) (⊕-monoʳ α p) (all-reduce r d (into g) (shift s) e)
all-reduce {α = α} r d g s (every m β p e) =
  every (other (s m) λ ()) (λ t → α ⊕ β t) (λ t → ⊕-monoʳ α (p t)) λ t →
    all-reduce r d (into g) (shift s) (e t)
all-reduce {α = α} {A = A} r d g s (some m t p e) with s m
... | here refl =
  cut (A [ t ]) (instance-part A t r) (above α p) (weaken (keep g) (all-inv (λ m → m) d t))
    (⊕-monoʳ α p)
    (subst (λ C → _ ⊢[ _ ∣ _ ] C ∷ _) (~-sub (t ▸) A) (all-reduce r d (into g) (shift s) e))
... | there n = some n t (⊕-monoʳ α p) (all-reduce r d (into g) (shift s) e)
all-reduce {α = α} r d g s (cut C r′ p e p′ f) =
  cut C r′ (⊕-monoʳ α p) (all-reduce r d (into g) (shift s) e) (⊕-monoʳ α p′) (all-reduce r d (into g) (shift s) f)

-- The cut formula a predicate atom: where its negation is an axiom, the
-- derivation of the atom; where it is a fiction, that derivation with
-- the atom left out.
pos-reduce :
  ∀ {α β p ts} → T ⊢[ α ∣ ρ ] pos p ts ∷ Γ → Γ ⊆ Λ → Δ ⊆ neg p ts ∷ Λ → T ⊢[ β ∣ ρ ] Δ
  → T ⊢[ α ⊕ β ∣ ρ ] Λ
pos-reduce d g s (same m) = same (other (s m) λ ())
pos-reduce d g s (apart x m) = apart x (other (s m) λ ())
pos-reduce {α = α} {β} d g s (clash m m′) with s m′
... | here refl = raise (≤⊕ α β) (weaken (with-head (other (s m) λ ()) g) d)
... | there n = clash (other (s m) λ ()) n
pos-reduce d g s (fact m x) = fact (other (s m) λ ()) x
pos-reduce {α = α} {β} d g s (fiction m x) with s m
... | here refl = raise (≤⊕ α β) (weaken g (drop (pos x) (λ m → m) d))
... | there n = fiction n x
pos-reduce {α = α} d g s (both m p e p′ f) =
  both (other (s m) λ ())
    (⊕-monoʳ α p) (pos-reduce d (into g) (shift s) e) (⊕-monoʳ α p′) (pos-reduce d (into g) (shift s) f)
pos-reduce {α = α} d g s (left m p e) =
  left (other (s m) λ ()) (⊕-monoʳ α p) (pos-reduce d (into g) (shift s) e)
pos-reduce {α = α} d g s (right m p e) =
  right (other (s m) λ ()) (⊕-monoʳ α p) (pos-reduce d (into g) (shift s) e)
pos-reduce {α = α} d g s (every m β p e) =
  every (other (s m) λ ()) (λ t → α ⊕ β t) (λ t → ⊕-monoʳ α (p t)) λ t →
    pos-reduce d (into g) (shift s) (e t)
pos-reduce {α = α} d g s (some m t p e) =
  some (other (s m) λ ()) t (⊕-monoʳ α p) (pos-reduce d (into g) (shift s) e)
pos-reduce {α = α} d g s (cut C r′ p e p′ f) =
  cut C r′ (⊕-monoʳ α p) (pos-reduce d (into g) (shift s) e) (⊕-monoʳ α p′) (pos-reduce d (into g) (shift s) f)

-- The cut formula an equation: one side is false and is left out.
eq-reduce : ∀ {α β s t} → T ⊢[ α ∣ ρ ] eq s t ∷ Γ → T ⊢[ β ∣ ρ ] ne s t ∷ Γ → T ⊢[ α ⊕ β ∣ ρ ] Γ
eq-reduce {α = α} {β} {s} {t} d e with s ≟ᵀ t
... | yes refl = raise (⊕≤ α β) (drop ne (λ m → m) e)
... | no n = raise (≤⊕ α β) (drop (eq n) (λ m → m) d)

private
  dual-or : ∀ A B → or A B ∷ Γ ⊆ or (~ ~ A) (~ ~ B) ∷ Γ
  dual-or A B (here e) = here (trans e (sym (cong₂ or (~~ A) (~~ B))))
  dual-or A B (there m) = there m

  rank-dual : ∀ {k} (C : Form 0) → rank C ≤ⁿ k → rank (~ C) ≤ⁿ k
  rank-dual {k} C r = subst (_≤ⁿ k) (sym (rank-~ C)) r

  dual-ex : ∀ (A : Form 1) → ex A ∷ Γ ⊆ ex (~ ~ A) ∷ Γ
  dual-ex A (here e) = here (trans e (sym (cong ex (~~ A))))
  dual-ex A (there m) = there m

-- A cut on a formula of rank at most the bound, below a power of ω.
reduce :
  ∀ {α β} C → rank C ≤ⁿ ρ → T ⊢[ α ∣ ρ ] C ∷ Γ → T ⊢[ β ∣ ρ ] ~ C ∷ Γ
  → ∀ γ → α < ω^⟨ γ ⟩ → β < ω^⟨ γ ⟩ → T ⊢[ ω^⟨ γ ⟩ ∣ ρ ] Γ
reduce (eq s t) r d e γ p q = raise (<⇒≤ (ω^-sum p q)) (eq-reduce d e)
reduce (ne s t) r d e γ p q = raise (<⇒≤ (ω^-sum q p)) (eq-reduce e d)
reduce (pos _ _) r d e γ p q = raise (<⇒≤ (ω^-sum p q)) (pos-reduce d (λ m → m) (λ m → m) e)
reduce (neg _ _) r d e γ p q = raise (<⇒≤ (ω^-sum q p)) (pos-reduce e (λ m → m) (λ m → m) d)
reduce (and A B) r d e γ p q = raise (<⇒≤ (ω^-sum p q)) (and-reduce r d (λ m → m) (λ m → m) e)
reduce (or A B) r d e γ p q =
  raise (<⇒≤ (ω^-sum q p)) (and-reduce (rank-dual (or A B) r) e (λ m → m) (dual-or A B) d)
reduce (all A) r d e γ p q = raise (<⇒≤ (ω^-sum p q)) (all-reduce r d (λ m → m) (λ m → m) e)
reduce (ex A) r d e γ p q =
  raise (<⇒≤ (ω^-sum q p)) (all-reduce (rank-dual (ex A) r) e (λ m → m) (dual-ex A) d)

-- Every cut of the greatest rank, at once.
elim : ∀ {α} → T ⊢[ α ∣ suc ρ ] Γ → T ⊢[ ω^⟨ α ⟩ ∣ ρ ] Γ
elim (same m) = same m
elim (apart x m) = apart x m
elim (clash m m′) = clash m m′
elim (fact m x) = fact m x
elim (fiction m x) = fiction m x
elim (both m p d p′ e) = both m (ω^-mono p) (elim d) (ω^-mono p′) (elim e)
elim (left m p d) = left m (ω^-mono p) (elim d)
elim (right m p d) = right m (ω^-mono p) (elim d)
elim (every m β p d) = every m (λ t → ω^⟨ β t ⟩) (λ t → ω^-mono (p t)) (λ t → elim (d t))
elim (some m t p d) = some m t (ω^-mono p) (elim d)
elim {ρ = ρ} {α = α} (cut C r p d p′ e) with rank C ℕₚ.<? ρ
... | yes r′ = cut C r′ (ω^-mono p) (elim d) (ω^-mono p′) (elim e)
... | no _ = reduce C (ℕₚ.≤-pred r) (elim d) (elim e) α (ω^-mono p) (ω^-mono p′)

-- So many ω's on top of each other, the last raised to α.
tower : ℕ → O → O
tower zero α = α
tower (suc k) α = tower k (ω^⟨ α ⟩)

-- With no cut at all.
cut-free : ∀ {α} → T ⊢[ α ∣ ρ ] Γ → T ⊢[ tower ρ α ∣ 0 ] Γ
cut-free {ρ = zero} d = d
cut-free {ρ = suc ρ} d = cut-free (elim d)
