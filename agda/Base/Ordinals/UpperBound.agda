{-# OPTIONS --safe #-}

-- What the first-order fragment cannot prove, from cut elimination.
--
-- A proof made with the rules of the connectives, the quantifiers,
-- equality and induction gives, for every choice of trees for its names,
-- an infinitary derivation below ω², and with its cuts eliminated, a
-- derivation with no cut below a tower of ω's: an ordinal below ε₀.
--
-- No rule of the calculus applies to a false equation alone, so the
-- fragment does not prove falsity; this asks for no model, only for the
-- cuts to go.
--
-- And a derivation with no cut of transfinite induction along an order,
-- for a predicate atom, bounds the order: if the fragment proves it, no
-- tree has rank ω^α or more in that order, where α is the height of the
-- derivation and so below ε₀ (the boundedness theorem). Hence transfinite induction is not proved in the fragment
-- along any order into which the ordinals below ε₀ can be laid in order.
module Base.Ordinals.UpperBound where

open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Nat using (ℕ; suc)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_; _≤_; 𝟘; 𝟙; _⊕_; ω^⟨_⟩; ω²; wf; <-≤; ≤-<; 𝟘≤; ≤⊕; ⊕-monoʳ)
open import Shared.Ordinals.Cantor as Cantor using (<⊕𝟙; <⇒≤; ω^-mono; ω^-sum)
open import Shared.ProofTheory.Closing as Closing
open import Shared.ProofTheory.CutElimination as CutElimination using (tower; cut-free)
open import Shared.ProofTheory.Embedding as Embedding using (embedding)
open import Shared.Reflection.FirstOrder as FirstOrder using (first-order)
open import Shared.Kernel.Step as Step using (check; _⊦_)
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Var; Pred; bound; free)
open S.Tree
open S.Tm
open S.Fm
open import Shared.ProofTheory.Tait as Tait

private
  variable
    T : Atoms

-- Consistency.

-- With no cut, falsity has no derivation: no rule applies to it.
no-falsity : ∀ {α} → ¬ (T ⊢[ α ∣ 0 ] ne nil nil ∷ [])
no-falsity (same (here ()))
no-falsity (same (there ()))
no-falsity (apart d (here refl)) = d refl
no-falsity (apart d (there ()))
no-falsity (clash (here ()) _)
no-falsity (clash (there ()) _)
no-falsity (fact (here ()) _)
no-falsity (fact (there ()) _)
no-falsity (fiction (here ()) _)
no-falsity (fiction (there ()) _)
no-falsity (both (here ()) _ _ _ _)
no-falsity (both (there ()) _ _ _ _)
no-falsity (left (here ()) _ _)
no-falsity (left (there ()) _ _)
no-falsity (right (here ()) _ _)
no-falsity (right (there ()) _ _)
no-falsity (every (here ()) _ _ _)
no-falsity (every (there ()) _ _ _)
no-falsity (some (here ()) _ _ _)
no-falsity (some (there ()) _ _ _)
no-falsity (cut _ () _ _ _ _)

-- What a first-order proof proves, for every choice of trees, with no
-- cut, at a height of ρ ω's on an ordinal below ω²: both depend on the
-- proof alone.
cut-free-embedding :
  ∀ π {g p} → first-order π ≡ true → check π ≡ just (g ⊦ p)
  → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → T ⊢[ tower ρ h ∣ 0 ] close η p ∷ Embedding.negs η g)
cut-free-embedding {T = T} π used accepted with embedding {T} π used accepted
... | h , small , ρ , d = h , small , ρ , λ η → cut-free (d η)

-- The fragment proves no falsity, by cut elimination and nothing else.
consistent : ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
consistent π used accepted with cut-free-embedding {T = none} π used accepted
... | _ , _ , _ , d = no-falsity (d (λ _ → atom "Nil"))

-- Refutation.

-- When a predicate atom counts as false, and when its negation does.
record Reading : Set₁ where
  field
    pos-false neg-false : Pred → List (Term 0) → Set

open Reading

-- A formula false, by a refutation that is a tree: a universal by one
-- instance, an existential by all of them.
data Refutes (ι : Reading) : Form 0 → Set where
  unequal : ∀ {s t} → s ≢ t → Refutes ι (eq s t)
  equal : ∀ {s} → Refutes ι (ne s s)
  atom⁺ : ∀ {p ts} → pos-false ι p ts → Refutes ι (pos p ts)
  atom⁻ : ∀ {p ts} → neg-false ι p ts → Refutes ι (neg p ts)
  andˡ : ∀ {A B} → Refutes ι A → Refutes ι (and A B)
  andʳ : ∀ {A B} → Refutes ι B → Refutes ι (and A B)
  or-both : ∀ {A B} → Refutes ι A → Refutes ι B → Refutes ι (or A B)
  all-at : ∀ {A} t → Refutes ι (A [ t ]) → Refutes ι (all A)
  ex-every : ∀ {A} → (∀ t → Refutes ι (A [ t ])) → Refutes ι (ex A)

-- With more atoms false, more is refuted.
refutes-more :
  ∀ {ι ι′} → (∀ {p ts} → pos-false ι p ts → pos-false ι′ p ts)
  → (∀ {p ts} → neg-false ι p ts → neg-false ι′ p ts) → ∀ {A} → Refutes ι A → Refutes ι′ A
refutes-more f g (unequal d) = unequal d
refutes-more f g equal = equal
refutes-more f g (atom⁺ x) = atom⁺ (f x)
refutes-more f g (atom⁻ x) = atom⁻ (g x)
refutes-more f g (andˡ r) = andˡ (refutes-more f g r)
refutes-more f g (andʳ r) = andʳ (refutes-more f g r)
refutes-more f g (or-both r r′) = or-both (refutes-more f g r) (refutes-more f g r′)
refutes-more f g (all-at t r) = all-at t (refutes-more f g r)
refutes-more f g (ex-every r) = ex-every λ t → refutes-more f g (r t)

-- No atom false.
nothing : Reading
nothing = record { pos-false = λ _ _ → ⊥ ; neg-false = λ _ _ → ⊥ }

-- A closed formula holds in a reading when its negation is refuted in
-- it: equations as they are, atoms as the reading has them, and the rest
-- as Tarski said, an implication holding when what it assumes is refuted
-- or what it concludes holds.
Holds-in : Reading → Form 0 → Set
Holds-in ι A = Refutes ι (~ A)

-- It holds outright when it holds with no atom false.
Holds : Form 0 → Set
Holds = Holds-in nothing

-- A reading of the atoms other than p₀: none both false and true, and
-- nothing said of p₀ of one tree.
record Base (p₀ : Pred) : Set₁ where
  field
    base : Reading
    exclusive : ∀ {p ts} → pos-false base p ts → neg-false base p ts → ⊥
    silent⁺ : ∀ {u} → pos-false base p₀ (lift u ∷ []) → ⊥
    silent⁻ : ∀ {u} → neg-false base p₀ (lift u ∷ []) → ⊥

open Base public

-- The reading with no atom false.
blank : ∀ {p₀} → Base p₀
blank = record { base = nothing ; exclusive = λ () ; silent⁺ = λ () ; silent⁻ = λ () }

-- A reading agrees with the atoms the calculus decides: it counts no
-- fact false and no fiction true; and those leave p₀ of one tree open.
record Agrees (T : Atoms) (p₀ : Pred) (ι : Reading) : Set where
  field
    facts : ∀ {p ts} → pos-false ι p ts → Fact T p ts → ⊥
    fictions : ∀ {p ts} → neg-false ι p ts → Fiction T p ts → ⊥
    open⁺ : ∀ {u} → Fact T p₀ (lift u ∷ []) → ⊥
    open⁻ : ∀ {u} → Fiction T p₀ (lift u ∷ []) → ⊥

open Agrees public

-- With no atom decided, every reading does.
agrees-none : ∀ {p₀ ι} → Agrees none p₀ ι
agrees-none = record { facts = λ _ () ; fictions = λ _ () ; open⁺ = λ () ; open⁻ = λ () }

-- Boundedness.

-- Every formula of a sequent refuted.
Refuted : Reading → Seq → Set
Refuted ι Δ = ∀ {A} → A ∈ Δ → Refutes ι A

nobody : Tree → Set
nobody _ = ⊥

module Bounded (p₀ : Pred) (ι₀ : Base p₀) (P : Form 2) where

  -- The order P is in the base reading, the nearer variable below the
  -- other.
  _≺_ : Tree → Tree → Set
  u ≺ t = Holds-in (base ι₀) (substᶠ (u ▸) (substᶠ (⇑ (t ▸)) P))

  -- Some tree not in p₀, with every tree below it in p₀: the negation of
  -- the order's being progressive for p₀.
  body : Form 1
  body = and (all (or (~ P) (pos p₀ (var 0F ∷ [])))) (neg p₀ (var 0F ∷ []))

  NP : Form 0
  NP = ex body

  -- The trees of rank at least β, out of reach from J: from every one,
  -- for every smaller ordinal, a step down to a tree of that rank, never
  -- into J.
  data Out (J : Tree → Set) : O → Tree → Set
  data Down (J : Tree → Set) (γ : O) (u : Tree) : Set

  data Out J where
    out : ∀ {β u} → ¬ J u → (∀ {γ} → γ < β → Down J γ u) → Out J β u

  data Down J γ u where
    down : ∀ y → y ≺ u → Out J γ y → Down J γ u

  out-anti : ∀ {J β γ u} → Out J β u → γ ≤ β → Out J γ u
  out-anti (out n f) q = out n λ p → f (<-≤ p q)

  _∪_ : (Tree → Set) → Tree → Tree → Set
  (J ∪ t) y = J y ⊎ y ≡ t

  -- Out of reach from J in γ ⊕ β, and t within reach in γ: out of reach
  -- from J and t in β.
  mutual
    compose : ∀ {J γ t} → ¬ Out J γ t → ∀ {β u} → Out J (γ ⊕ β) u → Out (J ∪ t) β u
    compose {J} {γ} {t} away {β} {u} (out n f) = out not-in λ p → compose-down away (f (⊕-monoʳ γ p))
      where
        not-in : ¬ (J ∪ t) u
        not-in (inj₁ j) = n j
        not-in (inj₂ e) = away (subst (Out J γ) e (out-anti (out n f) (≤⊕ γ β)))

    compose-down : ∀ {J γ t} → ¬ Out J γ t → ∀ {δ u} → Down J (γ ⊕ δ) u → Down (J ∪ t) δ u
    compose-down away (down y b o) = down y b (compose away o)

  -- An atom p₀ u false when u is out of reach from J in β, and its
  -- negation false when u is in J; the other atoms as the base has them.
  reading : (Tree → Set) → O → Reading
  reading J β = record
    { pos-false = λ p ts → (Σ[ u ∈ Tree ] p ≡ p₀ × ts ≡ lift u ∷ [] × Out J β u) ⊎ pos-false (base ι₀) p ts
    ; neg-false = λ p ts → (Σ[ u ∈ Tree ] p ≡ p₀ × ts ≡ lift u ∷ [] × J u) ⊎ neg-false (base ι₀) p ts
    }

  private
    lower : ∀ {J α β A} → β < α → Refutes (reading J (ω^⟨ α ⟩)) A → Refutes (reading J (ω^⟨ β ⟩)) A
    lower p =
      refutes-more
        (λ { (inj₁ (u , e , e′ , o)) → inj₁ (u , e , e′ , out-anti o (<⇒≤ (ω^-mono p))) ; (inj₂ x) → inj₂ x })
        (λ x → x)

    lowered :
      ∀ {J α β A Δ} → β < α → Refutes (reading J (ω^⟨ α ⟩)) A → Refuted (reading J (ω^⟨ α ⟩)) Δ
      → Refuted (reading J (ω^⟨ β ⟩)) (A ∷ Δ)
    lowered p a r (here refl) = lower p a
    lowered p a r (there m) = lower p (r m)

    apart-reading :
      ∀ {J β p ts} → pos-false (reading J β) p ts → neg-false (reading J β) p ts → ⊥
    apart-reading {J} (inj₁ (u , _ , e , out n _)) (inj₁ (v , _ , e′ , j)) =
      n (subst J (lift-injective (cong head (trans (sym e′) e))) j)
      where
        head : List (Term 0) → Term 0
        head (x ∷ _) = x
        head [] = atom "Nil"
    apart-reading (inj₁ (_ , refl , e , _)) (inj₂ y) = silent⁻ ι₀ (subst (neg-false (base ι₀) p₀) e y)
    apart-reading (inj₂ x) (inj₁ (_ , refl , e , _)) = silent⁺ ι₀ (subst (pos-false (base ι₀) p₀) e x)
    apart-reading (inj₂ x) (inj₂ y) = exclusive ι₀ x y

    from-base : ∀ {J β A} → Refutes (base ι₀) A → Refutes (reading J β) A
    from-base = refutes-more inj₂ inj₂

    from-holds : ∀ {J β u t} → u ≺ t → Refutes (reading J β) (substᶠ (u ▸) (substᶠ (⇑ (t ▸)) (~ P)))
    from-holds {u = u} {t} h =
      from-base
        (subst (Refutes (base ι₀))
          (sym (trans (cong (substᶠ (u ▸)) (~-sub (⇑ (t ▸)) P)) (~-sub (u ▸) _))) h)

  -- Where p₀ fails to be progressive, the step down: refuting the
  -- instance with J shows the tree within reach, and then adding it to J
  -- refutes the instance outright.
  progressive :
    ∀ {α β t Δ} → β < α → ∀ J → Refuted (reading J (ω^⟨ α ⟩)) Δ
    → (∀ J′ → Refuted (reading J′ (ω^⟨ β ⟩)) (body [ t ] ∷ Δ) → ⊥) → ⊥
  progressive {α} {β} {t} {Δ} p J r ih = ih (J ∪ t) refuted
    where
      not-body : Refutes (reading J (ω^⟨ β ⟩)) (body [ t ]) → ⊥
      not-body a = ih J λ { (here refl) → a ; (there m) → lower p (r m) }

      no-step : Down J (ω^⟨ β ⟩) t → ⊥
      no-step (down u b o) =
        not-body (andˡ (all-at u (or-both (from-holds b) (atom⁺ (inj₁ (u , refl , refl , o))))))

      reached : ¬ Out J (ω^⟨ β ⟩ ⊕ 𝟙) t
      reached (out _ f) = no-step (f (<⊕𝟙 (ω^⟨ β ⟩)))

      fits : ω^⟨ β ⟩ ⊕ 𝟙 ⊕ ω^⟨ β ⟩ ≤ ω^⟨ α ⟩
      fits = <⇒≤ (ω^-sum (ω^-sum (ω^-mono p) (ω^-mono (≤-< 𝟘≤ p))) (ω^-mono p))

      refuted : Refuted (reading (J ∪ t) (ω^⟨ β ⟩)) (body [ t ] ∷ Δ)
      refuted (here refl) = andʳ (atom⁻ (inj₁ (t , refl , refl , inj₂ refl)))
      refuted (there m) =
        refutes-more
          (λ { (inj₁ (u , e , e′ , o)) → inj₁ (u , e , e′ , compose reached (out-anti o fits))
             ; (inj₂ x) → inj₂ x })
          (λ { (inj₁ (u , e , e′ , j)) → inj₁ (u , e , e′ , inj₁ j) ; (inj₂ x) → inj₂ x })
          (r m)

  -- In a calculus whose decided atoms the base agrees with.
  module _ {T : Atoms} (fit : Agrees T p₀ (base ι₀)) where

    -- A derivation with no cut of a sequent with NP: the rest is not
    -- refuted when p₀ is read as the trees out of reach in ω^α.
    bounded :
      ∀ {α Γ Δ} → T ⊢[ α ∣ 0 ] Γ → Γ ⊆ NP ∷ Δ → ∀ J → Refuted (reading J (ω^⟨ α ⟩)) Δ → ⊥
    bounded (same m) s J r with r (other (s m) λ ())
    ... | unequal d = d refl
    bounded (apart d m) s J r with r (other (s m) λ ())
    ... | equal = d refl
    bounded (clash m m′) s J r with r (other (s m) λ ()) | r (other (s m′) λ ())
    ... | atom⁺ x | atom⁻ y = apart-reading x y
    bounded (fact m f) s J r with r (other (s m) λ ())
    ... | atom⁺ (inj₁ (_ , refl , refl , _)) = open⁺ fit f
    ... | atom⁺ (inj₂ x) = facts fit x f
    bounded (fiction m f) s J r with r (other (s m) λ ())
    ... | atom⁻ (inj₁ (_ , refl , refl , _)) = open⁻ fit f
    ... | atom⁻ (inj₂ x) = fictions fit x f
    bounded (both m p d p′ e) s J r with r (other (s m) λ ())
    ... | andˡ a = bounded d (shift s) J (lowered p a r)
    ... | andʳ b = bounded e (shift s) J (lowered p′ b r)
    bounded (left m p d) s J r with r (other (s m) λ ())
    ... | or-both a _ = bounded d (shift s) J (lowered p a r)
    bounded (right m p d) s J r with r (other (s m) λ ())
    ... | or-both _ b = bounded d (shift s) J (lowered p b r)
    bounded (every m β p d) s J r with r (other (s m) λ ())
    ... | all-at t a = bounded (d t) (shift s) J (lowered (p t) a r)
    bounded (some m t p d) s J r with s m
    ... | here refl = progressive p J r λ J′ r′ → bounded d (shift s) J′ r′
    ... | there n with r n
    ...   | ex-every f = bounded d (shift s) J (lowered p (f t) r)
    bounded (cut _ () _ _ _ _) s J r

    -- Induction along the order for p₀, at a tree, with no cut, beside
    -- formulas refuted in the base: the tree has rank below ω^α.
    rank-below :
      ∀ {α s Λ} → T ⊢[ α ∣ 0 ] pos p₀ (lift s ∷ []) ∷ NP ∷ Λ → Refuted (base ι₀) Λ
      → ¬ Out nobody (ω^⟨ α ⟩) s
    rank-below {s = s} {Λ} d rΛ o = bounded d swap nobody refuted
      where
        refuted : Refuted (reading nobody _) (pos p₀ (lift s ∷ []) ∷ Λ)
        refuted (here refl) = atom⁺ (inj₁ (s , refl , refl , o))
        refuted (there m) = from-base (rΛ m)

  -- The ordinals laid in order climb to every rank.
  climb : (f : O → Tree) → (∀ {β γ} → β < γ → f β ≺ f γ) → ∀ β → Out nobody β (f β)
  climb f up β = go (wf β)
    where
      go : ∀ {β} → Acc _<_ β → Out nobody β (f β)
      go (acc rs) = out (λ ()) λ p → down (f _) (up p) (go (rs p))

-- Transfinite induction for the atom p₀ along the order a formula
-- defines, the nearer bound variable below the other.
TI : Fm 2 → Pred → Fm 0
TI Prec p₀ = Imp (All (Imp (All (Imp Prec x)) x)) (All x)
  where
    x : ∀ {n} → Fm (suc n)
    x = Atomic p₀ (var (bound 0F) ∷ [])

-- u for the nearer bound variable and t for the other.
pair-at : Tree → Tree → Var 2 → Tm 0
pair-at u t (bound 0F) = S.embed u
pair-at u t (bound 1F) = S.embed t
pair-at u t (free x) = var (free x)

private
  embed-lift : ∀ {a b} (κ : Val a b) (u : Tree) → termᵗ κ (S.embed u) ≡ lift u
  embed-lift κ (atom s) = refl
  embed-lift κ (l ∙ r) = cong₂ _∙_ (embed-lift κ l) (embed-lift κ r)

-- The formula with u for the nearer bound variable and t for the other.
_⟨_,_⟩ : Fm 2 → Tree → Tree → Fm 0
Prec ⟨ u , t ⟩ = S.subst (pair-at u t) Prec

-- The order a formula of the fragment defines, read in the calculus:
-- u is below t when the formula holds outright of them.
order-reads :
  ∀ η Prec u t → substᶠ (u ▸) (substᶠ (⇑ (t ▸)) (form (↑ (↑ ⟪ η ⟫)) Prec)) ≡ close η (Prec ⟨ u , t ⟩)
order-reads η Prec u t =
  trans (cong (substᶠ (u ▸)) (substᶠ-form (⇑ (t ▸)) _ Prec))
    (trans (substᶠ-form (u ▸) _ Prec)
      (trans (form-cong pointwise Prec) (sym (form-subst ⟪ η ⟫ (pair-at u t) Prec))))
  where
    pointwise : ∀ x → sub (u ▸) (sub (⇑ (t ▸)) (↑ (↑ ⟪ η ⟫) x)) ≡ termᵗ ⟪ η ⟫ (pair-at u t x)
    pointwise (bound 0F) = sym (embed-lift ⟪ η ⟫ u)
    pointwise (bound 1F) = trans (ground (wk-lift t) (u ▸)) (sym (embed-lift ⟪ η ⟫ t))
    pointwise (free y) =
      ground (ground (trans (cong wk (wk-lift (η y))) (wk-lift (η y))) (⇑ (t ▸))) (u ▸)

-- Transfinite induction, read: the negation of progressiveness, or p₀
-- of every tree.
ti-reads :
  ∀ η Prec p₀
  → close η (TI Prec p₀) ≡ or (Bounded.NP p₀ blank (form (↑ (↑ ⟪ η ⟫)) Prec)) (all (pos p₀ (var 0F ∷ [])))
ti-reads η Prec p₀ =
  cong (λ Z → or (ex (and (all (or Z (pos p₀ (var 0F ∷ [])))) (neg p₀ (var 0F ∷ [])))) (all (pos p₀ (var 0F ∷ []))))
    (~~ (~ form (↑ (↑ ⟪ η ⟫)) Prec))

-- With no cut, transfinite induction along a formula, beside formulas
-- refuted in the base reading.
along-bounded :
  ∀ {α Λ} η Prec p₀ (ι₀ : Base p₀) → Agrees T p₀ (base ι₀)
  → T ⊢[ α ∣ 0 ] close η (TI Prec p₀) ∷ Λ → Refuted (base ι₀) Λ
  → ∀ s → ¬ Bounded.Out p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
along-bounded {T = T} {α} {Λ} η Prec p₀ ι₀ fit d held s =
  Bounded.rank-below p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) fit
    (all-inv swap (or-inv (λ m → m) (subst (λ C → T ⊢[ α ∣ 0 ] C ∷ Λ) (ti-reads η Prec p₀) d)) s) held

negs-refuted :
  ∀ {ι} η (g : List (Fm 0)) → (∀ {h} → h ∈ g → Holds-in ι (close η h)) → Refuted ι (Embedding.negs η g)
negs-refuted η (h ∷ g) held (here refl) = held (here refl)
negs-refuted η (h ∷ g) held (there m) = negs-refuted η g (λ m′ → held (there m′)) m

-- Laid in order along it, the ordinals below ε₀ would climb past the
-- bound.
no-climb :
  ∀ η Prec p₀ (ι₀ : Base p₀) α → (∀ s → ¬ Bounded.Out p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s)
  → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds-in (base ι₀) (close η (Prec ⟨ f β , f γ ⟩)))
no-climb η Prec p₀ ι₀ α limit f up =
  limit (f (ω^⟨ α ⟩)) (Bounded.climb p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) f laid (ω^⟨ α ⟩))
  where
    laid : ∀ {β γ} → β < γ → Bounded._≺_ p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) (f β) (f γ)
    laid {β} {γ} p = subst (Holds-in (base ι₀)) (sym (order-reads η Prec (f β) (f γ))) (up p)

-- If the fragment proves, from hypotheses, transfinite induction along
-- the order a formula defines, then, for an ordinal α below ε₀ that the
-- proof gives: with trees for the names that make the hypotheses hold
-- in a base reading of the other atoms, no tree has rank ω^α or more in
-- that order, read in the base.
ti-bounded-from :
  ∀ Prec p₀ (ι₀ : Base p₀) π {g} → first-order π ≡ true → check π ≡ just (g ⊦ TI Prec p₀)
  → Σ[ α ∈ O ] ∀ η → (∀ {h} → h ∈ g → Holds-in (base ι₀) (close η h))
    → ∀ s → ¬ Bounded.Out p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
ti-bounded-from Prec p₀ ι₀ π {g} used accepted with cut-free-embedding {T = none} π used accepted
... | h , _ , ρ , d =
  tower ρ h , λ η held → along-bounded η Prec p₀ ι₀ agrees-none (d η) (negs-refuted η g held)

-- The same, the hypotheses assumed by an implication.
ti-bounded-under :
  ∀ Hyp Prec p₀ (ι₀ : Base p₀) π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
  → Σ[ α ∈ O ] ∀ η → Holds-in (base ι₀) (close η Hyp)
    → ∀ s → ¬ Bounded.Out p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
ti-bounded-under Hyp Prec p₀ ι₀ π used accepted with cut-free-embedding {T = none} π used accepted
... | h , _ , ρ , d =
  tower ρ h , λ η held →
    along-bounded η Prec p₀ ι₀ agrees-none (weaken swap (or-inv (λ m → m) (d η))) λ { (here refl) → held }

-- With no hypotheses, and no atom false.
ti-bounded :
  ∀ Prec p₀ π → first-order π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → Σ[ α ∈ O ] ∀ η s → ¬ Bounded.Out p₀ blank (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
ti-bounded Prec p₀ π used accepted with ti-bounded-from Prec p₀ blank π used accepted
... | α , limit = α , λ η → limit η λ ()

-- So the fragment proves transfinite induction, from hypotheses that
-- hold in a reading of the other atoms, along no order into which the
-- ordinals below ε₀ can be laid in order in that reading.
not-along-ε₀-from :
  ∀ Prec p₀ (ι₀ : Base p₀) π {g} → first-order π ≡ true → check π ≡ just (g ⊦ TI Prec p₀)
  → ∀ η → (∀ {h} → h ∈ g → Holds-in (base ι₀) (close η h))
  → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds-in (base ι₀) (close η (Prec ⟨ f β , f γ ⟩)))
not-along-ε₀-from Prec p₀ ι₀ π used accepted η held
  with ti-bounded-from Prec p₀ ι₀ π used accepted
... | α , limit = no-climb η Prec p₀ ι₀ α (limit η held)

not-along-ε₀-under :
  ∀ Hyp Prec p₀ (ι₀ : Base p₀) π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
  → ∀ η → Holds-in (base ι₀) (close η Hyp)
  → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds-in (base ι₀) (close η (Prec ⟨ f β , f γ ⟩)))
not-along-ε₀-under Hyp Prec p₀ ι₀ π used accepted η held
  with ti-bounded-under Hyp Prec p₀ ι₀ π used accepted
... | α , limit = no-climb η Prec p₀ ι₀ α (limit η held)

not-along-ε₀ :
  ∀ Prec p₀ π → first-order π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds (close η (Prec ⟨ f β , f γ ⟩)))
not-along-ε₀ Prec p₀ π used accepted η with ti-bounded Prec p₀ π used accepted
... | α , limit = no-climb η Prec p₀ blank α (limit η)
