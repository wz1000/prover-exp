{-# OPTIONS --safe #-}

-- Infinitary derivations of closed formulas.
--
-- A formula is in negation normal form, its terms are trees and bound
-- variables, and its negation is its dual. A sequent is a list of closed
-- formulas, read as their disjunction. Equations between closed trees
-- are decided; so are the predicate atoms a theory of atoms decides, and
-- the others are literals proved only together with their negations. A
-- universal formula is proved by proving each of its instances, one for
-- every tree: the ω-rule.
--
-- A derivation carries a bound on its height, an ordinal below ε₀, and
-- one on its cuts: every cut formula is of a rank below it. The formula a
-- rule is applied to stays in the sequent, so there is no contraction
-- and no weakening among the rules.
module Shared.ProofTheory.Tait where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠ_)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s) renaming (_<_ to _<ⁿ_; _≤_ to _≤ⁿ_)
open import Data.Nat.Properties as ℕₚ using ()
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (yes; no)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; _≤_; <-trans; <-≤; <⇒≤; fin; fin-mono)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Pred)

private
  variable
    a b n : ℕ

data Term (n : ℕ) : Set where
  atom : String → Term n
  _∙_ : Term n → Term n → Term n
  var : Fin n → Term n

data Form (n : ℕ) : Set where
  eq ne : Term n → Term n → Form n
  pos neg : Pred → List (Term n) → Form n
  and or : Form n → Form n → Form n
  all ex : Form (suc n) → Form n

infix 7 ~_

~_ : Form n → Form n
~ eq s t = ne s t
~ ne s t = eq s t
~ pos p ts = neg p ts
~ neg p ts = pos p ts
~ and A B = or (~ A) (~ B)
~ or A B = and (~ A) (~ B)
~ all A = ex (~ A)
~ ex A = all (~ A)

~~ : (A : Form n) → ~ ~ A ≡ A
~~ (eq s t) = refl
~~ (ne s t) = refl
~~ (pos p ts) = refl
~~ (neg p ts) = refl
~~ (and A B) = cong₂ and (~~ A) (~~ B)
~~ (or A B) = cong₂ or (~~ A) (~~ B)
~~ (all A) = cong all (~~ A)
~~ (ex A) = cong ex (~~ A)

rank : Form n → ℕ
rank (and A B) = suc (rank A ⊔ rank B)
rank (or A B) = suc (rank A ⊔ rank B)
rank (all A) = suc (rank A)
rank (ex A) = suc (rank A)
rank _ = zero

rank-~ : (A : Form n) → rank (~ A) ≡ rank A
rank-~ (eq s t) = refl
rank-~ (ne s t) = refl
rank-~ (pos p ts) = refl
rank-~ (neg p ts) = refl
rank-~ (and A B) = cong₂ (λ x y → suc (x ⊔ y)) (rank-~ A) (rank-~ B)
rank-~ (or A B) = cong₂ (λ x y → suc (x ⊔ y)) (rank-~ A) (rank-~ B)
rank-~ (all A) = cong suc (rank-~ A)
rank-~ (ex A) = cong suc (rank-~ A)

-- Substitution.

Sub : ℕ → ℕ → Set
Sub a b = Fin a → Term b

sub : Sub a b → Term a → Term b
sub σ (atom s) = atom s
sub σ (l ∙ r) = sub σ l ∙ sub σ r
sub σ (var i) = σ i

subs : Sub a b → List (Term a) → List (Term b)
subs σ [] = []
subs σ (t ∷ ts) = sub σ t ∷ subs σ ts

wk : Term n → Term (suc n)
wk = sub (λ i → var (suc i))

⇑ : Sub a b → Sub (suc a) (suc b)
⇑ σ zero = var zero
⇑ σ (suc i) = wk (σ i)

substᶠ : Sub a b → Form a → Form b
substᶠ σ (eq s t) = eq (sub σ s) (sub σ t)
substᶠ σ (ne s t) = ne (sub σ s) (sub σ t)
substᶠ σ (pos p ts) = pos p (subs σ ts)
substᶠ σ (neg p ts) = neg p (subs σ ts)
substᶠ σ (and A B) = and (substᶠ σ A) (substᶠ σ B)
substᶠ σ (or A B) = or (substᶠ σ A) (substᶠ σ B)
substᶠ σ (all A) = all (substᶠ (⇑ σ) A)
substᶠ σ (ex A) = ex (substᶠ (⇑ σ) A)

lift : Tree → Term n
lift (atom s) = atom s
lift (l ∙ r) = lift l ∙ lift r

-- The tree for the variable bound nearest.
_▸ : Tree → Sub (suc n) n
(t ▸) zero = lift t
(t ▸) (suc i) = var i

infixl 8 _[_]

_[_] : Form (suc n) → Tree → Form n
A [ t ] = substᶠ (t ▸) A

~-sub : (σ : Sub a b) (A : Form a) → substᶠ σ (~ A) ≡ ~ substᶠ σ A
~-sub σ (eq s t) = refl
~-sub σ (ne s t) = refl
~-sub σ (pos p ts) = refl
~-sub σ (neg p ts) = refl
~-sub σ (and A B) = cong₂ or (~-sub σ A) (~-sub σ B)
~-sub σ (or A B) = cong₂ and (~-sub σ A) (~-sub σ B)
~-sub σ (all A) = cong ex (~-sub (⇑ σ) A)
~-sub σ (ex A) = cong all (~-sub (⇑ σ) A)

rank-sub : (σ : Sub a b) (A : Form a) → rank (substᶠ σ A) ≡ rank A
rank-sub σ (eq s t) = refl
rank-sub σ (ne s t) = refl
rank-sub σ (pos p ts) = refl
rank-sub σ (neg p ts) = refl
rank-sub σ (and A B) = cong₂ (λ x y → suc (x ⊔ y)) (rank-sub σ A) (rank-sub σ B)
rank-sub σ (or A B) = cong₂ (λ x y → suc (x ⊔ y)) (rank-sub σ A) (rank-sub σ B)
rank-sub σ (all A) = cong suc (rank-sub (⇑ σ) A)
rank-sub σ (ex A) = cong suc (rank-sub (⇑ σ) A)

private
  first second : Term n → Term n
  first (l ∙ _) = l
  first t = t
  second (_ ∙ r) = r
  second t = t

∙-injectiveˡ : ∀ {l r l′ r′ : Term n} → l ∙ r ≡ l′ ∙ r′ → l ≡ l′
∙-injectiveˡ refl = refl

∙-injectiveʳ : ∀ {l r l′ r′ : Term n} → l ∙ r ≡ l′ ∙ r′ → r ≡ r′
∙-injectiveʳ refl = refl

lift-injective : ∀ {u v} → lift {n} u ≡ lift v → u ≡ v
lift-injective {u = atom s} {atom t} refl = refl
lift-injective {u = atom _} {_ ∙ _} ()
lift-injective {u = _ ∙ _} {atom _} ()
lift-injective {u = _ ∙ _} {_ ∙ _} e =
  cong₂ _∙_ (lift-injective (cong first e)) (lift-injective (cong second e))

_≟ᵀ_ : DecidableEquality (Term n)
atom s ≟ᵀ atom t with s ≟ˢ t
... | yes refl = yes refl
... | no d = no λ { refl → d refl }
atom _ ≟ᵀ (_ ∙ _) = no λ ()
atom _ ≟ᵀ var _ = no λ ()
(_ ∙ _) ≟ᵀ atom _ = no λ ()
(l ∙ r) ≟ᵀ (l′ ∙ r′) with l ≟ᵀ l′ | r ≟ᵀ r′
... | yes refl | yes refl = yes refl
... | no d | _ = no λ { refl → d refl }
... | _ | no d = no λ { refl → d refl }
(_ ∙ _) ≟ᵀ var _ = no λ ()
var _ ≟ᵀ atom _ = no λ ()
var _ ≟ᵀ (_ ∙ _) = no λ ()
var i ≟ᵀ var j with i ≟ᶠ j
... | yes refl = yes refl
... | no d = no λ { refl → d refl }

-- Derivations.

Seq : Set
Seq = List (Form 0)

-- The atoms the calculus decides: those that are facts, an axiom, and
-- those that are fictions, whose negation is one; none is both. Equations
-- between closed trees are always decided.
record Atoms : Set₁ where
  field
    Fact Fiction : Pred → List (Term 0) → Set
    never-both : ∀ {p ts} → Fact p ts → Fiction p ts → ⊥

open Atoms public

-- No atom decided.
none : Atoms
none = record { Fact = λ _ _ → ⊥ ; Fiction = λ _ _ → ⊥ ; never-both = λ () }

private
  variable
    T : Atoms
    α α′ β γ : O
    ρ ρ′ : ℕ
    Γ Δ : Seq
    A B C L : Form 0
    s t : Term 0
    p : Pred
    ts : List (Term 0)

infix 3 _⊢[_∣_]_

data _⊢[_∣_]_ (T : Atoms) : O → ℕ → Seq → Set where
  same : eq s s ∈ Γ → T ⊢[ α ∣ ρ ] Γ
  apart : s ≢ t → ne s t ∈ Γ → T ⊢[ α ∣ ρ ] Γ
  clash : pos p ts ∈ Γ → neg p ts ∈ Γ → T ⊢[ α ∣ ρ ] Γ
  fact : pos p ts ∈ Γ → Fact T p ts → T ⊢[ α ∣ ρ ] Γ
  fiction : neg p ts ∈ Γ → Fiction T p ts → T ⊢[ α ∣ ρ ] Γ
  both : and A B ∈ Γ → β < α → T ⊢[ β ∣ ρ ] A ∷ Γ → γ < α → T ⊢[ γ ∣ ρ ] B ∷ Γ → T ⊢[ α ∣ ρ ] Γ
  left : or A B ∈ Γ → β < α → T ⊢[ β ∣ ρ ] A ∷ Γ → T ⊢[ α ∣ ρ ] Γ
  right : or A B ∈ Γ → β < α → T ⊢[ β ∣ ρ ] B ∷ Γ → T ⊢[ α ∣ ρ ] Γ
  every :
    ∀ {A} → all A ∈ Γ → (β : Tree → O) → (∀ t → β t < α) → (∀ t → T ⊢[ β t ∣ ρ ] A [ t ] ∷ Γ)
    → T ⊢[ α ∣ ρ ] Γ
  some : ∀ {A} → ex A ∈ Γ → ∀ t → β < α → T ⊢[ β ∣ ρ ] A [ t ] ∷ Γ → T ⊢[ α ∣ ρ ] Γ
  cut : ∀ C → rank C <ⁿ ρ → β < α → T ⊢[ β ∣ ρ ] C ∷ Γ → γ < α → T ⊢[ γ ∣ ρ ] ~ C ∷ Γ → T ⊢[ α ∣ ρ ] Γ

-- A greater bound on the height.
raise : α ≤ α′ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α′ ∣ ρ ] Γ
raise _ (same m) = same m
raise _ (apart d m) = apart d m
raise _ (clash m m′) = clash m m′
raise _ (fact m f) = fact m f
raise _ (fiction m f) = fiction m f
raise q (both m p d p′ e) = both m (<-≤ p q) d (<-≤ p′ q) e
raise q (left m p d) = left m (<-≤ p q) d
raise q (right m p d) = right m (<-≤ p q) d
raise q (every m β p d) = every m β (λ t → <-≤ (p t) q) d
raise q (some m t p d) = some m t (<-≤ p q) d
raise q (cut C r p d p′ e) = cut C r (<-≤ p q) d (<-≤ p′ q) e

-- A greater bound on the cuts.
widen : ρ ≤ⁿ ρ′ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α ∣ ρ′ ] Γ
widen _ (same m) = same m
widen _ (apart d m) = apart d m
widen _ (clash m m′) = clash m m′
widen _ (fact m f) = fact m f
widen _ (fiction m f) = fiction m f
widen q (both m p d p′ e) = both m p (widen q d) p′ (widen q e)
widen q (left m p d) = left m p (widen q d)
widen q (right m p d) = right m p (widen q d)
widen q (every m β p d) = every m β p (λ t → widen q (d t))
widen q (some m t p d) = some m t p (widen q d)
widen q (cut C r p d p′ e) = cut C (ℕₚ.<-≤-trans r q) p (widen q d) p′ (widen q e)

keep : Γ ⊆ Δ → A ∷ Γ ⊆ A ∷ Δ
keep s (here e) = here e
keep s (there m) = there (s m)

-- More formulas in the sequent.
weaken : Γ ⊆ Δ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α ∣ ρ ] Δ
weaken s (same m) = same (s m)
weaken s (apart d m) = apart d (s m)
weaken s (clash m m′) = clash (s m) (s m′)
weaken s (fact m f) = fact (s m) f
weaken s (fiction m f) = fiction (s m) f
weaken s (both m p d p′ e) = both (s m) p (weaken (keep s) d) p′ (weaken (keep s) e)
weaken s (left m p d) = left (s m) p (weaken (keep s) d)
weaken s (right m p d) = right (s m) p (weaken (keep s) d)
weaken s (every m β p d) = every (s m) β p (λ t → weaken (keep s) (d t))
weaken s (some m t p d) = some (s m) t p (weaken (keep s) d)
weaken s (cut C r p d p′ e) = cut C r p (weaken (keep s) d) p′ (weaken (keep s) e)

-- Inversion: the formula a rule would be applied to, replaced by what
-- the rule asks for, at no greater height and with no greater cuts.

other : A ∈ C ∷ Δ → A ≢ C → A ∈ Δ
other (here e) d = ⊥-elim (d e)
other (there m) _ = m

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

and-inv₁ : Γ ⊆ and A B ∷ Δ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α ∣ ρ ] A ∷ Δ
and-inv₁ s (same m) = same (there (other (s m) λ ()))
and-inv₁ s (apart d m) = apart d (there (other (s m) λ ()))
and-inv₁ s (clash m m′) = clash (there (other (s m) λ ())) (there (other (s m′) λ ()))
and-inv₁ s (fact m f) = fact (there (other (s m) λ ())) f
and-inv₁ s (fiction m f) = fiction (there (other (s m) λ ())) f
and-inv₁ s (both m p d p′ e) with s m
... | here refl = raise (<⇒≤ p) (weaken twice (and-inv₁ (shift s) d))
... | there n =
  both (there n) p (weaken swap (and-inv₁ (shift s) d)) p′ (weaken swap (and-inv₁ (shift s) e))
and-inv₁ s (left m p d) =
  left (there (other (s m) λ ())) p (weaken swap (and-inv₁ (shift s) d))
and-inv₁ s (right m p d) =
  right (there (other (s m) λ ())) p (weaken swap (and-inv₁ (shift s) d))
and-inv₁ s (every m β p d) =
  every (there (other (s m) λ ())) β p (λ t → weaken swap (and-inv₁ (shift s) (d t)))
and-inv₁ s (some m t p d) =
  some (there (other (s m) λ ())) t p (weaken swap (and-inv₁ (shift s) d))
and-inv₁ s (cut C r p d p′ e) =
  cut C r p (weaken swap (and-inv₁ (shift s) d)) p′ (weaken swap (and-inv₁ (shift s) e))

and-inv₂ : Γ ⊆ and A B ∷ Δ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α ∣ ρ ] B ∷ Δ
and-inv₂ s (same m) = same (there (other (s m) λ ()))
and-inv₂ s (apart d m) = apart d (there (other (s m) λ ()))
and-inv₂ s (clash m m′) = clash (there (other (s m) λ ())) (there (other (s m′) λ ()))
and-inv₂ s (fact m f) = fact (there (other (s m) λ ())) f
and-inv₂ s (fiction m f) = fiction (there (other (s m) λ ())) f
and-inv₂ s (both m p d p′ e) with s m
... | here refl = raise (<⇒≤ p′) (weaken twice (and-inv₂ (shift s) e))
... | there n =
  both (there n) p (weaken swap (and-inv₂ (shift s) d)) p′ (weaken swap (and-inv₂ (shift s) e))
and-inv₂ s (left m p d) =
  left (there (other (s m) λ ())) p (weaken swap (and-inv₂ (shift s) d))
and-inv₂ s (right m p d) =
  right (there (other (s m) λ ())) p (weaken swap (and-inv₂ (shift s) d))
and-inv₂ s (every m β p d) =
  every (there (other (s m) λ ())) β p (λ t → weaken swap (and-inv₂ (shift s) (d t)))
and-inv₂ s (some m t p d) =
  some (there (other (s m) λ ())) t p (weaken swap (and-inv₂ (shift s) d))
and-inv₂ s (cut C r p d p′ e) =
  cut C r p (weaken swap (and-inv₂ (shift s) d)) p′ (weaken swap (and-inv₂ (shift s) e))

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

  in₂ : A ∈ Δ → A ∈ B ∷ C ∷ Δ
  in₂ m = there (there m)

or-inv : Γ ⊆ or A B ∷ Δ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α ∣ ρ ] A ∷ B ∷ Δ
or-inv s (same m) = same (in₂ (other (s m) λ ()))
or-inv s (apart d m) = apart d (in₂ (other (s m) λ ()))
or-inv s (clash m m′) = clash (in₂ (other (s m) λ ())) (in₂ (other (s m′) λ ()))
or-inv s (fact m f) = fact (in₂ (other (s m) λ ())) f
or-inv s (fiction m f) = fiction (in₂ (other (s m) λ ())) f
or-inv s (both m p d p′ e) =
  both (in₂ (other (s m) λ ())) p (weaken under₂ (or-inv (shift s) d))
    p′ (weaken under₂ (or-inv (shift s) e))
or-inv s (left m p d) with s m
... | here refl = raise (<⇒≤ p) (weaken dropˡ (or-inv (shift s) d))
... | there n = left (in₂ n) p (weaken under₂ (or-inv (shift s) d))
or-inv s (right m p d) with s m
... | here refl = raise (<⇒≤ p) (weaken dropʳ (or-inv (shift s) d))
... | there n = right (in₂ n) p (weaken under₂ (or-inv (shift s) d))
or-inv s (every m β p d) =
  every (in₂ (other (s m) λ ())) β p (λ t → weaken under₂ (or-inv (shift s) (d t)))
or-inv s (some m t p d) =
  some (in₂ (other (s m) λ ())) t p (weaken under₂ (or-inv (shift s) d))
or-inv s (cut C r p d p′ e) =
  cut C r p (weaken under₂ (or-inv (shift s) d)) p′ (weaken under₂ (or-inv (shift s) e))

all-inv : ∀ {A} → Γ ⊆ all A ∷ Δ → T ⊢[ α ∣ ρ ] Γ → ∀ u → T ⊢[ α ∣ ρ ] A [ u ] ∷ Δ
all-inv s (same m) u = same (there (other (s m) λ ()))
all-inv s (apart d m) u = apart d (there (other (s m) λ ()))
all-inv s (clash m m′) u = clash (there (other (s m) λ ())) (there (other (s m′) λ ()))
all-inv s (fact m f) u = fact (there (other (s m) λ ())) f
all-inv s (fiction m f) u = fiction (there (other (s m) λ ())) f
all-inv s (both m p d p′ e) u =
  both (there (other (s m) λ ())) p (weaken swap (all-inv (shift s) d u))
    p′ (weaken swap (all-inv (shift s) e u))
all-inv s (left m p d) u =
  left (there (other (s m) λ ())) p (weaken swap (all-inv (shift s) d u))
all-inv s (right m p d) u =
  right (there (other (s m) λ ())) p (weaken swap (all-inv (shift s) d u))
all-inv s (every m β p d) u with s m
... | here refl = raise (<⇒≤ (p u)) (weaken twice (all-inv (shift s) (d u) u))
... | there n = every (there n) β p (λ t → weaken swap (all-inv (shift s) (d t) u))
all-inv s (some m t p d) u =
  some (there (other (s m) λ ())) t p (weaken swap (all-inv (shift s) d u))
all-inv s (cut C r p d p′ e) u =
  cut C r p (weaken swap (all-inv (shift s) d u)) p′ (weaken swap (all-inv (shift s) e u))

-- The literals that are false: equations, and the atoms decided.
data Wrong (T : Atoms) : Form 0 → Set where
  eq : s ≢ t → Wrong T (eq s t)
  ne : Wrong T (ne s s)
  pos : Fiction T p ts → Wrong T (pos p ts)
  neg : Fact T p ts → Wrong T (neg p ts)

private
  literal : Form n → Bool
  literal (eq _ _) = true
  literal (ne _ _) = true
  literal (pos _ _) = true
  literal (neg _ _) = true
  literal _ = false

  wrong-literal : Wrong T L → literal L ≡ true
  wrong-literal (eq _) = refl
  wrong-literal ne = refl
  wrong-literal (pos _) = refl
  wrong-literal (neg _) = refl

  -- A formula that is no literal is not the one left out.
  past : Wrong T L → literal A ≡ false → A ∈ L ∷ Δ → A ∈ Δ
  past w f (here refl) with trans (sym f) (wrong-literal w)
  ... | ()
  past w f (there m) = m

-- A false literal can be left out.
drop : Wrong T L → Γ ⊆ L ∷ Δ → T ⊢[ α ∣ ρ ] Γ → T ⊢[ α ∣ ρ ] Δ
drop w s (same m) with s m | w
... | here refl | eq d = ⊥-elim (d refl)
... | there n | _ = same n
drop w s (apart d m) with s m | w
... | here refl | ne = ⊥-elim (d refl)
... | there n | _ = apart d n
drop w s (clash m m′) with s m | s m′ | w
... | here refl | here () | _
... | here refl | there n′ | pos f = fiction n′ f
... | there n | here refl | neg f = fact n f
... | there n | there n′ | _ = clash n n′
drop {T = T} w s (fact m f) with s m | w
... | here refl | pos f′ = ⊥-elim (never-both T f f′)
... | there n | _ = fact n f
drop {T = T} w s (fiction m f) with s m | w
... | here refl | neg f′ = ⊥-elim (never-both T f′ f)
... | there n | _ = fiction n f
drop w s (both m p d p′ e) =
  both (past w refl (s m)) p (drop w (shift s) d) p′ (drop w (shift s) e)
drop w s (left m p d) = left (past w refl (s m)) p (drop w (shift s) d)
drop w s (right m p d) = right (past w refl (s m)) p (drop w (shift s) d)
drop w s (every m β p d) = every (past w refl (s m)) β p (λ t → drop w (shift s) (d t))
drop w s (some m t p d) = some (past w refl (s m)) t p (drop w (shift s) d)
drop w s (cut C r p d p′ e) = cut C r p (drop w (shift s) d) p′ (drop w (shift s) e)

-- A formula or its negation, with no cut, at a height twice its rank.

double : ℕ → ℕ
double zero = zero
double (suc k) = suc (suc (double k))

private
  up : ∀ k → fin k < fin (suc k)
  up k = fin-mono (ℕₚ.n<1+n k)

  firstᵣ : ∀ {x y k} → suc (x ⊔ y) ≤ⁿ suc k → x ≤ⁿ k
  firstᵣ (s≤s p) = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ _) p

  secondᵣ : ∀ {x y k} → suc (x ⊔ y) ≤ⁿ suc k → y ≤ⁿ k
  secondᵣ (s≤s p) = ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ _) p

  instᵣ : ∀ {k} (A : Form 1) t → suc (rank A) ≤ⁿ suc k → rank (A [ t ]) ≤ⁿ k
  instᵣ A t (s≤s p) = subst (_≤ⁿ _) (sym (rank-sub (t ▸) A)) p

excluded : ∀ k A → rank A ≤ⁿ k → A ∈ Γ → ~ A ∈ Γ → T ⊢[ fin (double k) ∣ ρ ] Γ
excluded k (eq s t) _ m m′ with s ≟ᵀ t
... | yes refl = same m
... | no d = apart d m′
excluded k (ne s t) _ m m′ with s ≟ᵀ t
... | yes refl = same m′
... | no d = apart d m
excluded k (pos p ts) _ m m′ = clash m m′
excluded k (neg p ts) _ m m′ = clash m′ m
excluded (suc k) (and A B) r m m′ =
  both m (up (suc (double k)))
    (left (there m′) (up (double k)) (excluded k A (firstᵣ r) (there (here refl)) (here refl)))
    (up (suc (double k)))
    (right (there m′) (up (double k)) (excluded k B (secondᵣ r) (there (here refl)) (here refl)))
excluded (suc k) (or A B) r m m′ =
  both m′ (up (suc (double k)))
    (left (there m) (up (double k)) (excluded k A (firstᵣ r) (here refl) (there (here refl))))
    (up (suc (double k)))
    (right (there m) (up (double k)) (excluded k B (secondᵣ r) (here refl) (there (here refl))))
excluded (suc k) (all A) r m m′ =
  every m (λ _ → fin (suc (double k))) (λ _ → up (suc (double k))) λ t →
    some (there m′) t (up (double k))
      (excluded k (A [ t ]) (instᵣ A t r) (there (here refl)) (here (sym (~-sub (t ▸) A))))
excluded (suc k) (ex A) r m m′ =
  every m′ (λ _ → fin (suc (double k))) (λ _ → up (suc (double k))) λ t →
    some (there m) t (up (double k))
      (excluded k (A [ t ]) (instᵣ A t r) (here refl) (there (here (sym (~-sub (t ▸) A)))))

