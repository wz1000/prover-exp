{-# OPTIONS --safe #-}

-- The equations of the order fix it.
--
-- In any model of the predicates in which the equations of `Notations`
-- are true, the three atoms of the order read as `Exact` reads them: what
-- continues what, what is below what, and which trees are notations, each
-- by recursion on the last argument. So formulas over those atoms, a
-- notation said of one tree, are true in such a model exactly where they
-- are in that of `Exact`, and its upper bound holds of every model of the
-- equations.
open import Data.Integer using (ℤ)
open import Shared.Kernel.Syntax as Syntax using (Tree)

module Base.Programs.Uniqueness
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℤ → Tree → Tree → Set)
  (Memberᴹ : ℤ → Tree → Tree → Tree → Set)
  where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.Empty using (⊥)
open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong₂)
open import Relation.Nullary using (does; ¬_; yes; no)

open import Shared.Ordinals.Cantor as Cantor using (O; _<_)
open import Shared.ProofTheory.Closing as Closing using (Trees)
open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_; _≟ᵗ_)
import Base.Ordinals.Exact as X
open import Shared.ProofTheory.Notations as Notations using (Hyp)
open import Base.Programs.Passed as Passed using (is; does-so; both-true)
open import Shared.Semantics.Semantics Evalᴹ Typeᴹ Memberᴹ using (⟦_⟧; ⟦_⟧ᵗ; Env; _↔_; _▹_)
import Data.Fin
import Shared.Semantics.Semantics as Semantics
open import Shared.Kernel.Step as Step using (Proof; check; _⊦_)
open import Shared.Kernel.Syntax as Syntax hiding (Tree; subst)
open import Shared.ProofTheory.Truth as Truth using (ruled)
open import Base.Ordinals.UpperBound as UpperBound using (TI; _⟨_,_⟩)
open import Shared.Reflection.FirstOrder as FirstOrder using (first-order)

private
  -- The atoms, as the model has them.
  N′ : Tree → Set
  N′ x = Typeᴹ (+ 1) x x

  L′ : Tree → Tree → Set
  L′ x y = Typeᴹ (+ 0) x y

  E′ : Tree → Tree → Set
  E′ p x = Typeᴹ (+ 2) p x

  first : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  first b refl = refl

  second : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  second a refl = ∨-zeroʳ a

  self : ∀ s → does (s ≟ᵗʳᵉᵉ s) ≡ true
  self s = does-so (s ≟ᵗʳᵉᵉ s) refl

  atom-pair : ∀ {s} {l r : Tree} → ¬ (atom s ≡ l ∙ r)
  atom-pair ()

module _ (equations : ∀ (η : Env 0) → ⟦ Hyp ⟧ η) where

  private
    eqs = equations (λ _ → Nil)

    n-atom = proj₁ eqs
    n-nil = proj₁ (proj₂ eqs)
    n-left = proj₁ (proj₂ (proj₂ eqs))
    n-right = proj₁ (proj₂ (proj₂ (proj₂ eqs)))
    n-bound = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))
    n-one = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs)))))
    n-more = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))))
    l-atom = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs)))))))
    l-pair = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))))))
    l-left = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs)))))))))
    l-here = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))))))))
    l-right = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs)))))))))))
    e-atom = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))))))))))
    e-pair =
      proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs)))))))))))))
    e-refl =
      proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))))))))))))
    e-step =
      proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ eqs))))))))))))))

  -- What continues p.
  continues-unique : ∀ p x → E′ p x ↔ (X.continues p x ≡ true)
  continues-unique p (atom s) = to , from
    where
      to : E′ p (atom s) → X.continues p (atom s) ≡ true
      to e with e-atom p (atom s) e
      ... | inj₁ refl = self p
      ... | inj₂ (_ , _ , q) = Data.Empty.⊥-elim (atom-pair q)

      from : X.continues p (atom s) ≡ true → E′ p (atom s)
      from h = subst (E′ p) (sym (is (atom s ≟ᵗʳᵉᵉ p) h)) (e-refl p)
  continues-unique p (l ∙ r) = to , from
    where
      to : E′ p (l ∙ r) → X.continues p (l ∙ r) ≡ true
      to e with e-pair p l r e
      ... | inj₁ q = first (X.continues p l) (does-so ((l ∙ r) ≟ᵗʳᵉᵉ p) q)
      ... | inj₂ e′ = second (does ((l ∙ r) ≟ᵗʳᵉᵉ p)) (proj₁ (continues-unique p l) e′)

      from : X.continues p (l ∙ r) ≡ true → E′ p (l ∙ r)
      from h with X.continues-pair p l r h
      ... | inj₁ q = subst (E′ p) (sym q) (e-refl p)
      ... | inj₂ c = e-step p l r (proj₂ (continues-unique p l) c)

  -- What is below y, by recursion on y.
  below-unique : ∀ y x → L′ x y ↔ (X.below x y ≡ true)
  below-unique (atom s) x = to , λ ()
    where
      to : L′ x (atom s) → X.below x (atom s) ≡ true
      to h with l-atom x (atom s) h
      ... | _ , _ , q = Data.Empty.⊥-elim (atom-pair q)
  below-unique (b ∙ a) x = to , from
    where
      to : L′ x (b ∙ a) → X.below x (b ∙ a) ≡ true
      to h with l-pair x b a h
      ... | inj₁ l = first ((does (x ≟ᵗʳᵉᵉ b)) ∨ X.beyond b a x) (proj₁ (below-unique b x) l)
      ... | inj₂ (inj₁ refl) = second (X.below x x) (first (X.beyond x a x) (self x))
      ... | inj₂ (inj₂ (c , ca , cx)) =
        second (X.below x b) (second (does (x ≟ᵗʳᵉᵉ b))
          (X.beyond-complete b a c x (proj₁ (below-unique a c) ca) (proj₁ (continues-unique (b ∙ c) x) cx)))

      from : X.below x (b ∙ a) ≡ true → L′ x (b ∙ a)
      from h with X.below-pair x b a h
      ... | inj₁ l = l-left x b a (proj₂ (below-unique b x) l)
      ... | inj₂ (inj₁ refl) = l-here x a
      ... | inj₂ (inj₂ (c , ca , cx)) =
        l-right x b a c (proj₂ (below-unique a c) ca) (proj₂ (continues-unique (b ∙ c) x) cx)

  -- Which trees are notations.
  notation-unique : ∀ x → N′ x ↔ (X.notation x ≡ true)
  notation-unique (atom s) = to , from
    where
      to : N′ (atom s) → X.notation (atom s) ≡ true
      to h with n-atom (atom s) h
      ... | inj₁ refl = refl
      ... | inj₂ (_ , _ , q) = Data.Empty.⊥-elim (atom-pair q)

      from : X.notation (atom s) ≡ true → N′ (atom s)
      from h = subst N′ (sym (is (atom s ≟ᵗʳᵉᵉ Nil) h)) n-nil
  notation-unique (b ∙ a) = to , from
    where
      fits : N′ (b ∙ a) → X.fits b a ≡ true
      fits h with n-bound b a h
      ... | inj₁ refl = refl
      ... | inj₂ (b′ , a′ , refl , inj₁ refl) = first (X.below a a) (self a)
      ... | inj₂ (b′ , a′ , refl , inj₂ l) = second (does (a ≟ᵗʳᵉᵉ a′)) (proj₁ (below-unique a′ a) l)

      to : N′ (b ∙ a) → X.notation (b ∙ a) ≡ true
      to h
        rewrite proj₁ (notation-unique b) (n-left b a h) | proj₁ (notation-unique a) (n-right b a h) | fits h = refl

      from : X.notation (b ∙ a) ≡ true → N′ (b ∙ a)
      from h with X.notation-bound b a h
      ... | inj₁ refl = n-one a (proj₂ (notation-unique a) (X.notation-right b a h))
      ... | inj₂ (b′ , a′ , refl , f) =
        n-more b′ a′ a (proj₂ (notation-unique (b′ ∙ a′)) (X.notation-left (b′ ∙ a′) a h))
          (proj₂ (notation-unique a) (X.notation-right (b′ ∙ a′) a h))
          (fit f)
        where
          fit : a ≡ a′ ⊎ X.below a a′ ≡ true → a ≡ a′ ⊎ L′ a a′
          fit (inj₁ q) = inj₁ q
          fit (inj₂ l) = inj₂ (proj₂ (below-unique a′ a) l)

  -- So a formula over the atoms of the order, a notation said of one
  -- tree, is true in the model exactly where it is in that of `Exact`.

  private
    module S = Semantics (λ _ _ _ _ → ⊥) X.Typeᴹ (λ _ _ _ _ → ⊥)

    term-same : ∀ {n} (t : Tm n) η → ⟦ t ⟧ᵗ η ≡ S.⟦ t ⟧ᵗ η
    term-same (atom _) η = refl
    term-same (l ∙ r) η = cong₂ _∙_ (term-same l η) (term-same r η)
    term-same (var _) η = refl

    _⇔_ : Set → Set → Set
    A ⇔ B = A ↔ B

    both-ways : ∀ {A B C D : Set} → A ↔ B → C ↔ D → (A × C) ↔ (B × D)
    both-ways (f , g) (h , k) = (λ (a , c) → f a , h c) , (λ (b , d) → g b , k d)

    either-way : ∀ {A B C D : Set} → A ↔ B → C ↔ D → (A ⊎ C) ↔ (B ⊎ D)
    either-way (f , g) (h , k) =
      (λ { (inj₁ a) → inj₁ (f a) ; (inj₂ c) → inj₂ (h c) }) , (λ { (inj₁ b) → inj₁ (g b) ; (inj₂ d) → inj₂ (k d) })

    implies : ∀ {A B C D : Set} → A ↔ B → C ↔ D → (A → C) ↔ (B → D)
    implies (f , g) (h , k) = (λ u b → h (u (g b))) , (λ v a → k (v (f a)))

    along : ∀ {A B : Set} → A ≡ B → A ↔ B
    along refl = (λ a → a) , (λ a → a)

    then : ∀ {A B C : Set} → A ↔ B → B ↔ C → A ↔ C
    then (f , g) (h , k) = (λ a → h (f a)) , (λ c → g (k c))

  -- The atoms of the order, the first argument of a notation repeated.
  order : ∀ {n} → Pred → Tm n → Tm n → Bool
  order (SameType (+ 0)) _ _ = true
  order (SameType (+ 1)) s t = does (s ≟ᵗ t)
  order (SameType (+ 2)) _ _ = true
  order _ _ _ = false

  over-order : ∀ {n} → Fm n → Bool
  over-order (Equal _ _) = true
  over-order (Atomic p (s ∷ t ∷ [])) = order p s t
  over-order (Atomic _ _) = false
  over-order Bot = true
  over-order (And p q) = over-order p ∧ over-order q
  over-order (Or p q) = over-order p ∧ over-order q
  over-order (Imp p q) = over-order p ∧ over-order q
  over-order (All p) = over-order p
  over-order (Ex p) = over-order p

  private
    atom-same : ∀ {n} p (s t : Tm n) η → order p s t ≡ true → ⟦ Atomic p (s ∷ t ∷ []) ⟧ η ↔ S.⟦ Atomic p (s ∷ t ∷ []) ⟧ η
    atom-same (SameType (+ 0)) s t η _
      rewrite term-same s η | term-same t η = below-unique (S.⟦ t ⟧ᵗ η) (S.⟦ s ⟧ᵗ η)
    atom-same (SameType (+ 1)) s t η d with is (s ≟ᵗ t) d
    ... | refl rewrite term-same s η = notation-unique (S.⟦ s ⟧ᵗ η)
    atom-same (SameType (+ 2)) s t η _
      rewrite term-same s η | term-same t η = continues-unique (S.⟦ s ⟧ᵗ η) (S.⟦ t ⟧ᵗ η)
    atom-same (SameType (+ suc (suc (suc _)))) s t η ()
    atom-same (SameType Data.Integer.-[1+ _ ]) s t η ()
    atom-same Evaluates s t η ()
    atom-same (SameMember _) s t η ()

    pt : ∀ {n} (η : Env n) v x → (η ▹ v) x ≡ (η S.▹ v) x
    pt η v (bound Data.Fin.zero) = refl
    pt η v (bound (Data.Fin.suc i)) = refl
    pt η v (free y) = refl

  alike : ∀ {n} (φ : Fm n) → over-order φ ≡ true → ∀ η → ⟦ φ ⟧ η ↔ S.⟦ φ ⟧ η
  alike (Equal s t) _ η rewrite term-same s η | term-same t η = along refl
  alike (Atomic p (s ∷ t ∷ [])) d η = atom-same p s t η d
  alike (Atomic p []) () η
  alike (Atomic p (_ ∷ [])) () η
  alike (Atomic p (_ ∷ _ ∷ _ ∷ _)) () η
  alike Bot _ η = along refl
  alike (And p q) d η with both-true (over-order p) d
  ... | dp , dq = both-ways (alike p dp η) (alike q dq η)
  alike (Or p q) d η with both-true (over-order p) d
  ... | dp , dq = either-way (alike p dp η) (alike q dq η)
  alike (Imp p q) d η with both-true (over-order p) d
  ... | dp , dq = implies (alike p dp η) (alike q dq η)
  alike (All p) d η =
    (λ f v → proj₁ (S.ext p (pt η v)) (proj₁ (alike p d (η ▹ v)) (f v)))
    , (λ f v → proj₂ (alike p d (η ▹ v)) (proj₂ (S.ext p (pt η v)) (f v)))
  alike (Ex p) d η =
    (λ (v , h) → v , proj₁ (S.ext p (pt η v)) (proj₁ (alike p d (η ▹ v)) h))
    , (λ (v , h) → v , proj₂ (alike p d (η ▹ v)) (proj₂ (S.ext p (pt η v)) h))

  private
    neither : ∀ {b c} → b ≡ true → c ≡ true → b ∧ c ≡ true
    neither refl refl = refl

    order-sub : ∀ {a b} (σ : Var a → Tm b) p s t → order p s t ≡ true → order p (sub σ s) (sub σ t) ≡ true
    order-sub σ (SameType (+ 0)) s t d = refl
    order-sub σ (SameType (+ 1)) s t d with is (s ≟ᵗ t) d
    ... | refl = does-so (sub σ s ≟ᵗ sub σ s) refl
    order-sub σ (SameType (+ 2)) s t d = refl
    order-sub σ (SameType (+ suc (suc (suc _)))) s t ()
    order-sub σ (SameType Data.Integer.-[1+ _ ]) s t ()
    order-sub σ Evaluates s t ()
    order-sub σ (SameMember _) s t ()

    over-sub : ∀ {a b} (σ : Var a → Tm b) (φ : Fm a) → over-order φ ≡ true → over-order (Syntax.subst σ φ) ≡ true
    over-sub σ (Equal _ _) d = refl
    over-sub σ (Atomic p (s ∷ t ∷ [])) d = order-sub σ p s t d
    over-sub σ (Atomic p []) ()
    over-sub σ (Atomic p (_ ∷ [])) ()
    over-sub σ (Atomic p (_ ∷ _ ∷ _ ∷ _)) ()
    over-sub σ Bot d = refl
    over-sub σ (And p q) d with both-true (over-order p) d
    ... | dp , dq = neither (over-sub σ p dp) (over-sub σ q dq)
    over-sub σ (Or p q) d with both-true (over-order p) d
    ... | dp , dq = neither (over-sub σ p dp) (over-sub σ q dq)
    over-sub σ (Imp p q) d with both-true (over-order p) d
    ... | dp , dq = neither (over-sub σ p dp) (over-sub σ q dq)
    over-sub σ (All p) d = over-sub (under σ) p d
    over-sub σ (Ex p) d = over-sub (under σ) p d

  -- The upper bound of `Exact`, read in every model of the equations.
  unprovable-in-every-model :
    ∀ Prec p₀ → ruled X.order-atom Prec ≡ true → over-order Prec ≡ true
    → ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
    → ∀ (η : Trees) (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (X.Std.env η))
  unprovable-in-every-model Prec p₀ rp op π used accepted η f up =
    X.unprovable Prec p₀ rp π used accepted η f λ {β} {γ} p →
      proj₁ (alike (Prec ⟨ f β , f γ ⟩) (over-sub _ Prec op) (X.Std.env η)) (up p)
