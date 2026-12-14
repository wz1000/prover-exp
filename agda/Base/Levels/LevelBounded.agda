{-# OPTIONS --safe #-}

open import Data.Empty using (⊥)
open import Data.List using (List)
open import Relation.Nullary using (Dec)

open import Base.Levels.LevelFormulas as LevelFormulas using (Atom; Kind; stage)
import Shared.ProofTheory.Tait as T
open T using (Term)

-- What a derivation of the calculus with stages cannot prove.
--
-- With no cut, no rule applies to a false equation alone, and a
-- derivation of transfinite induction along an order, for an atom of one
-- argument, bounds the order: no tree has rank ω^α or more in it, for α
-- the height. The proof is that of `UpperBound`, the atom read as false
-- of the trees out of reach in ω^α steps down: the atoms at a stage that
-- are not decided are never read, so a sequent that has one is never
-- refuted, and the rules that fold and unfold them ask for nothing. With
-- the cuts below ω^ρ eliminated (`LevelStages`), the height becomes
-- φ(ρ, α); so a derivation with cuts below ω^ρ and height α, for ρ below
-- ε₀ and α below φ(ε₀, 0), proves transfinite induction along no order
-- along which the ordinals below φ(ε₀, 0) are laid in order.
module Base.Levels.LevelBounded
  (Fact Fiction : Atom → List (Term 0) → Set)
  (never-both : ∀ {x ts} → Fact x ts → Fiction x ts → ⊥)
  (Complex : Kind → List (Term 0) → Set)
  (complex? : ∀ k ts → Dec (Complex k ts))
  (not-fact : ∀ {k γ ts} → Complex k ts → Fact (stage k γ) ts → ⊥)
  (not-fiction : ∀ {k γ ts} → Complex k ts → Fiction (stage k γ) ts → ⊥)
  (clause : Kind → List (Term 0) → T.Form 0)
  where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Patterns using (0F)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open LevelFormulas hiding (Atom; Kind; stage)
open T using (_▸; ⇑; lift; lift-injective)
open import Shared.Kernel.Syntax as Syntax using (Tree; Pred; atom)
open import Shared.Ordinals.Veblen as Veblen using (O; term; _<_; _≤_; lt; le; <-≤; ≤-<; <⇒≤; <-trans; wf; ≤-refl)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; 𝟙; _⊕_; φ; ω^⟨_⟩; ε₀; ⊕-monoʳ; ≤⊕; <⊕𝟙; ω^-mono; ω^-closed; 𝟘≤)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (φ-<-fst; ω^-fixed; <φ; 𝟘<φ)
open import Shared.ProofTheory.VeblenElimination as VeblenElimination using (⊕-assoc)
open import Base.Levels.LevelStages Fact Fiction never-both Complex complex? not-fact not-fiction clause

private
  variable
    α β γ ρ : O
    Γ Δ Λ : Seq

-- When an atom counts as false, and when its negation does.
record Reading : Set₁ where
  field
    pos-false neg-false : Atom → List (Term 0) → Set

open Reading

data Refutes (ι : Reading) : SForm 0 → Set where
  unequal : ∀ {s t} → s ≢ t → Refutes ι (eq s t)
  equal : ∀ {s} → Refutes ι (ne s s)
  atom⁺ : ∀ {x ts} → pos-false ι x ts → Refutes ι (pos x ts)
  atom⁻ : ∀ {x ts} → neg-false ι x ts → Refutes ι (neg x ts)
  andˡ : ∀ {A B} → Refutes ι A → Refutes ι (and A B)
  andʳ : ∀ {A B} → Refutes ι B → Refutes ι (and A B)
  or-both : ∀ {A B} → Refutes ι A → Refutes ι B → Refutes ι (or A B)
  all-at : ∀ {A} t → Refutes ι (A [ t ]ˢ) → Refutes ι (all A)
  ex-every : ∀ {A} → (∀ t → Refutes ι (A [ t ]ˢ)) → Refutes ι (ex A)

refutes-more :
  ∀ {ι ι′} → (∀ {x ts} → pos-false ι x ts → pos-false ι′ x ts)
  → (∀ {x ts} → neg-false ι x ts → neg-false ι′ x ts) → ∀ {A} → Refutes ι A → Refutes ι′ A
refutes-more f g (unequal d) = unequal d
refutes-more f g equal = equal
refutes-more f g (atom⁺ x) = atom⁺ (f x)
refutes-more f g (atom⁻ x) = atom⁻ (g x)
refutes-more f g (andˡ r) = andˡ (refutes-more f g r)
refutes-more f g (andʳ r) = andʳ (refutes-more f g r)
refutes-more f g (or-both r r′) = or-both (refutes-more f g r) (refutes-more f g r′)
refutes-more f g (all-at t r) = all-at t (refutes-more f g r)
refutes-more f g (ex-every r) = ex-every λ t → refutes-more f g (r t)

Holds-in : Reading → SForm 0 → Set
Holds-in ι A = Refutes ι (~ A)

Refuted : Reading → Seq → Set
Refuted ι Δ = ∀ {A} → A ∈ Δ → Refutes ι A

-- A reading of the atoms other than p₀ of one tree: never an atom both
-- ways, none of p₀ of one tree, no complex atom, and no fact false nor
-- fiction true.
record Base (p₀ : Pred) : Set₁ where
  field
    known : Reading
    exclusive : ∀ {x ts} → pos-false known x ts → neg-false known x ts → ⊥
    silent⁺ : ∀ {u} → pos-false known (LevelFormulas.base p₀) (lift u ∷ []) → ⊥
    silent⁻ : ∀ {u} → neg-false known (LevelFormulas.base p₀) (lift u ∷ []) → ⊥
    opaque⁺ : ∀ {k γ ts} → Complex k ts → pos-false known (stage k γ) ts → ⊥
    opaque⁻ : ∀ {k γ ts} → Complex k ts → neg-false known (stage k γ) ts → ⊥
    facts : ∀ {x ts} → pos-false known x ts → Fact x ts → ⊥
    fictions : ∀ {x ts} → neg-false known x ts → Fiction x ts → ⊥
    open⁺ : ∀ {u} → Fact (LevelFormulas.base p₀) (lift u ∷ []) → ⊥
    open⁻ : ∀ {u} → Fiction (LevelFormulas.base p₀) (lift u ∷ []) → ⊥

open Base public

nobody : Tree → Set
nobody _ = ⊥

private
  other : ∀ {A C} → A ∈ C ∷ Δ → A ≢ C → A ∈ Δ
  other (here e) d = ⊥-elim (d e)
  other (there m) _ = m

  shift : ∀ {A C} → Γ ⊆ C ∷ Δ → A ∷ Γ ⊆ C ∷ A ∷ Δ
  shift s (here e) = there (here e)
  shift s (there m) with s m
  ... | here e = here e
  ... | there m′ = there (there m′)

  swap : ∀ {A B} → A ∷ B ∷ Δ ⊆ B ∷ A ∷ Δ
  swap (here e) = there (here e)
  swap (there (here e)) = here e
  swap (there (there m)) = there (there m)

  nothing-below : ¬ α < 𝟘
  nothing-below (lt ())

-- With no cut, falsity has no derivation; nor, the cuts eliminated, has it
-- one with cuts below any ω^ρ.

no-falsity : ¬ (⊢[ α , 𝟘 ] ne (T.atom "Nil") (T.atom "Nil") ∷ [])
no-falsity (cut _ q _ _ _ _) = nothing-below q
no-falsity (rule (by i (there ()) a) h hs ds)
no-falsity (rule (by i (here e) a) h hs ds) with at-ne i e
... | by-apart n = n refl

consistent : ∀ ρ → ¬ (⊢[ α , ω^⟨ ρ ⟩ ] ne (T.atom "Nil") (T.atom "Nil") ∷ [])
consistent ρ d = no-falsity (elim ρ (weaken ≤-refl (le (inj₂ refl)) d))

module Bounded (p₀ : Pred) (ι₀ : Base p₀) (P : SForm 2) where

  -- The order P is in the base reading, the nearer variable below the
  -- other.
  _≺_ : Tree → Tree → Set
  u ≺ t = Holds-in (known ι₀) (substˢ (u ▸) (substˢ (⇑ (t ▸)) P))

  -- Some tree not in p₀, with every tree below it in p₀.
  body : SForm 1
  body =
    and (all (or (~ P) (pos (LevelFormulas.base p₀) (T.var 0F ∷ []))))
      (neg (LevelFormulas.base p₀) (T.var 0F ∷ []))

  NP : SForm 0
  NP = ex body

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

  mutual
    compose : ∀ {J γ t} → ¬ Out J γ t → ∀ {β u} → Out J (γ ⊕ β) u → Out (J ∪ t) β u
    compose {J} {γ} {t} away {β} {u} (out n f) = out not-in λ p → compose-down away (f (⊕-monoʳ γ p))
      where
        not-in : ¬ (J ∪ t) u
        not-in (inj₁ j) = n j
        not-in (inj₂ e) = away (subst (Out J γ) e (out-anti (out n f) (≤⊕ γ β)))

    compose-down : ∀ {J γ t} → ¬ Out J γ t → ∀ {δ u} → Down J (γ ⊕ δ) u → Down (J ∪ t) δ u
    compose-down away (down y b o) = down y b (compose away o)

  -- p₀ of u false when u is out of reach from J in β, its negation false
  -- when u is in J; the other atoms as the base has them.
  reading : (Tree → Set) → O → Reading
  reading J β = record
    { pos-false = λ y ts →
        (Σ[ u ∈ Tree ] y ≡ LevelFormulas.base p₀ × ts ≡ lift u ∷ [] × Out J β u) ⊎ pos-false (known ι₀) y ts
    ; neg-false = λ y ts →
        (Σ[ u ∈ Tree ] y ≡ LevelFormulas.base p₀ × ts ≡ lift u ∷ [] × J u) ⊎ neg-false (known ι₀) y ts
    }

  private
    weaker : ∀ {J α β A} → β < α → Refutes (reading J (ω^⟨ α ⟩)) A → Refutes (reading J (ω^⟨ β ⟩)) A
    weaker p =
      refutes-more
        (λ { (inj₁ (u , e , e′ , o)) → inj₁ (u , e , e′ , out-anti o (<⇒≤ (ω^-mono p))) ; (inj₂ y) → inj₂ y })
        (λ y → y)

    lowered :
      ∀ {J α β A Δ} → β < α → Refutes (reading J (ω^⟨ α ⟩)) A → Refuted (reading J (ω^⟨ α ⟩)) Δ
      → Refuted (reading J (ω^⟨ β ⟩)) (A ∷ Δ)
    lowered p a r (here refl) = weaker p a
    lowered p a r (there m) = weaker p (r m)

    head : List (Term 0) → Term 0
    head (y ∷ _) = y
    head [] = T.atom "Nil"

    apart-reading : ∀ {J β y ts} → pos-false (reading J β) y ts → neg-false (reading J β) y ts → ⊥
    apart-reading {J} (inj₁ (u , _ , e , out n _)) (inj₁ (v , _ , e′ , j)) =
      n (subst J (lift-injective (cong head (trans (sym e′) e))) j)
    apart-reading (inj₁ (_ , refl , e , _)) (inj₂ y) = silent⁻ ι₀ (subst (neg-false (known ι₀) _) e y)
    apart-reading (inj₂ y) (inj₁ (_ , refl , e , _)) = silent⁺ ι₀ (subst (pos-false (known ι₀) _) e y)
    apart-reading (inj₂ y) (inj₂ z) = exclusive ι₀ y z

    from-base : ∀ {J β A} → Refutes (known ι₀) A → Refutes (reading J β) A
    from-base = refutes-more inj₂ inj₂

    from-holds : ∀ {J β u t} → u ≺ t → Refutes (reading J β) (substˢ (u ▸) (substˢ (⇑ (t ▸)) (~ P)))
    from-holds {u = u} {t} h =
      from-base
        (subst (Refutes (known ι₀))
          (sym (trans (cong (substˢ (u ▸)) (~-subˢ (⇑ (t ▸)) P)) (~-subˢ (u ▸) _))) h)

    -- A complex atom is never refuted.
    complex⁺ : ∀ {J β k γ ts} → Complex k ts → pos-false (reading J β) (stage k γ) ts → ⊥
    complex⁺ c (inj₁ (_ , () , _))
    complex⁺ c (inj₂ y) = opaque⁺ ι₀ c y

    complex⁻ : ∀ {J β k γ ts} → Complex k ts → neg-false (reading J β) (stage k γ) ts → ⊥
    complex⁻ c (inj₁ (_ , () , _))
    complex⁻ c (inj₂ y) = opaque⁻ ι₀ c y

    fact-true : ∀ {J β y ts} → pos-false (reading J β) y ts → Fact y ts → ⊥
    fact-true (inj₁ (_ , refl , refl , _)) f = open⁺ ι₀ f
    fact-true (inj₂ y) f = facts ι₀ y f

    fiction-false : ∀ {J β y ts} → neg-false (reading J β) y ts → Fiction y ts → ⊥
    fiction-false (inj₁ (_ , refl , refl , _)) f = open⁻ ι₀ f
    fiction-false (inj₂ y) f = fictions ι₀ y f

  -- Where p₀ fails to be progressive, the step down.
  progressive :
    ∀ {α β t Δ} → β < α → ∀ J → Refuted (reading J (ω^⟨ α ⟩)) Δ
    → (∀ J′ → Refuted (reading J′ (ω^⟨ β ⟩)) (body [ t ]ˢ ∷ Δ) → ⊥) → ⊥
  progressive {α} {β} {t} {Δ} p J r ih = ih (J ∪ t) refuted
    where
      not-body : Refutes (reading J (ω^⟨ β ⟩)) (body [ t ]ˢ) → ⊥
      not-body a = ih J λ { (here refl) → a ; (there m) → weaker p (r m) }

      no-step : Down J (ω^⟨ β ⟩) t → ⊥
      no-step (down u b o) =
        not-body (andˡ (all-at u (or-both (from-holds b) (atom⁺ (inj₁ (u , refl , refl , o))))))

      reached : ¬ Out J (ω^⟨ β ⟩ ⊕ 𝟙) t
      reached (out _ f) = no-step (f (<⊕𝟙 (ω^⟨ β ⟩)))

      fits : ω^⟨ β ⟩ ⊕ 𝟙 ⊕ ω^⟨ β ⟩ ≤ ω^⟨ α ⟩
      fits =
        <⇒≤ (ω^-closed {γ = α} (ω^-closed {γ = α} (ω^-mono p) (ω^-mono (≤-< 𝟘≤ p))) (ω^-mono p))

      refuted : Refuted (reading (J ∪ t) (ω^⟨ β ⟩)) (body [ t ]ˢ ∷ Δ)
      refuted (here refl) = andʳ (atom⁻ (inj₁ (t , refl , refl , inj₂ refl)))
      refuted (there m) =
        refutes-more
          (λ { (inj₁ (u , e , e′ , o)) → inj₁ (u , e , e′ , compose reached (out-anti o fits))
             ; (inj₂ y) → inj₂ y })
          (λ { (inj₁ (u , e , e′ , j)) → inj₁ (u , e , e′ , inj₁ j) ; (inj₂ y) → inj₂ y })
          (r m)

  -- A derivation with no cut of a sequent with NP: the rest is not
  -- refuted when p₀ is read as the trees out of reach in ω^α.
  bounded : ∀ {α Γ Δ} → ⊢[ α , 𝟘 ] Γ → Γ ⊆ NP ∷ Δ → ∀ J → Refuted (reading J (ω^⟨ α ⟩)) Δ → ⊥
  bounded (cut _ q _ _ _ _) s J r = nothing-below q
  bounded (rule (by (same _) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | unequal d = d refl
  bounded (rule (by (apart _ _ n) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | equal = n refl
  bounded (rule (by (clash p ts) m a) h hs ds) s J r
    with r (other (s m) λ ()) | r (other (s (a (here refl))) λ ())
  ... | atom⁺ y | atom⁻ z = apart-reading y z
  bounded (rule (by (fact _ _ f) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | atom⁺ y = fact-true y f
  bounded (rule (by (fiction _ _ f) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | atom⁻ y = fiction-false {β = 𝟘} y f
  bounded (rule (by (both _ _) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | andˡ y = bounded (ds true) (shift s) J (lowered (hs true) y r)
  ... | andʳ y = bounded (ds false) (shift s) J (lowered (hs false) y r)
  bounded (rule (by (left _ _) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | or-both y _ = bounded (ds tt) (shift s) J (lowered (hs tt) y r)
  bounded (rule (by (right _ _) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | or-both _ y = bounded (ds tt) (shift s) J (lowered (hs tt) y r)
  bounded (rule (by (every _) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | all-at t y = bounded (ds t) (shift s) J (lowered (hs t) y r)
  bounded (rule (by (some _ t) m a) h hs ds) s J r with s m
  ... | here refl = progressive (hs tt) J r λ J′ r′ → bounded (ds tt) (shift s) J′ r′
  ... | there n with r n
  ...   | ex-every f = bounded (ds tt) (shift s) J (lowered (hs tt) (f t) r)
  bounded (rule (by (fold _ _ _ c _) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | atom⁺ y = complex⁺ c y
  bounded (rule (by (unfold _ _ _ c) m a) h hs ds) s J r with r (other (s m) λ ())
  ... | atom⁻ y = complex⁻ {β = 𝟘} c y

  -- Induction along the order for p₀, at a tree, with no cut, beside
  -- formulas refuted in the base: the tree has rank below ω^α.
  rank-below :
    ∀ {α s Λ} → ⊢[ α , 𝟘 ] pos (LevelFormulas.base p₀) (lift s ∷ []) ∷ NP ∷ Λ → Refuted (known ι₀) Λ
    → ¬ Out nobody (ω^⟨ α ⟩) s
  rank-below {s = s} {Λ} d rΛ o = bounded d swap nobody refuted
    where
      refuted : Refuted (reading nobody _) (pos (LevelFormulas.base p₀) (lift s ∷ []) ∷ Λ)
      refuted (here refl) = atom⁺ (inj₁ (s , refl , refl , o))
      refuted (there m) = from-base (rΛ m)

  -- The ordinals laid in order climb to every rank.
  climb : (f : O → Tree) → (∀ {β γ} → β < γ → f β ≺ f γ) → ∀ β → Out nobody β (f β)
  climb f up β = go (wf β)
    where
      go : ∀ {β} → Acc _<_ β → Out nobody β (f β)
      go (acc rs) = out (λ ()) λ p → down (f _) (up p) (go (rs p))

  -- Those below an ordinal laid in order climb to every rank below it.
  climb-below :
    ∀ λ₀ (f : O → Tree) → (∀ {β γ} → β < γ → γ < λ₀ → f β ≺ f γ) → ∀ β → β < λ₀ → Out nobody β (f β)
  climb-below λ₀ f up β b = go (wf β) b
    where
      go : ∀ {β} → Acc _<_ β → β < λ₀ → Out nobody β (f β)
      go (acc rs) b = out (λ ()) λ p → down (f _) (up p b) (go (rs p) (<-trans p b))

  -- Transfinite induction for p₀ along P: the negation of its being
  -- progressive, or p₀ of every tree.
  TI : SForm 0
  TI = or NP (all (pos (LevelFormulas.base p₀) (T.var 0F ∷ [])))

  -- With no cut, beside formulas refuted in the base: every tree has rank
  -- below ω^α.
  along-bounded : ∀ {α Λ} → ⊢[ α , 𝟘 ] TI ∷ Λ → Refuted (known ι₀) Λ → ∀ s → ¬ Out nobody (ω^⟨ α ⟩) s
  along-bounded d rΛ s = rank-below (all-inv swap (or-inv (λ m → m) d) s) rΛ

  -- With cuts below ω^ρ: below ω^φ(ρ, α).
  ti-bounded :
    ∀ {α Λ} ρ → ⊢[ α , ω^⟨ ρ ⟩ ] TI ∷ Λ → Refuted (known ι₀) Λ → ∀ s → ¬ Out nobody (ω^⟨ φ ρ α ⟩) s
  ti-bounded ρ d = along-bounded (elim ρ (weaken ≤-refl (le (inj₂ refl)) d))

  -- So if ρ is below ε₀ and α below φ(ε₀, 0), the ordinals below φ(ε₀, 0)
  -- cannot be laid in order along P.
  not-along-φ-ε₀ :
    ∀ {α Λ ρ} → ρ < ε₀ → α < φ ε₀ 𝟘 → ⊢[ α , ω^⟨ ρ ⟩ ] TI ∷ Λ → Refuted (known ι₀) Λ
    → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → γ < φ ε₀ 𝟘 → f β ≺ f γ)
  not-along-φ-ε₀ {α} {ρ = ρ} r a d rΛ f up =
    ti-bounded ρ d rΛ (f (ω^⟨ φ ρ α ⟩)) (climb-below (φ ε₀ 𝟘) f up (ω^⟨ φ ρ α ⟩) below)
    where
      below : ω^⟨ φ ρ α ⟩ < φ ε₀ 𝟘
      below with ω^-mono {φ ρ α} {φ ε₀ 𝟘} (φ-<-fst {β′ = 𝟘} r a)
      ... | lt p = lt (subst (term (ω^⟨ φ ρ α ⟩) Veblen.<ᵛ_) (ω^-fixed {ε₀} {𝟘} (𝟘<φ {𝟙} {𝟘})) p)
