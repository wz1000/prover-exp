{-# OPTIONS --safe #-}

-- The program's order is true of the notations: what `Exact` reads the
-- atoms of the order as, the program checks, with some hint, at some
-- depth. So the ordinals below ω_k are laid in order along the program's
-- order below ω_k, as they are along that of `Exact`.
module Base.Programs.ProgramTrue where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-trans)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; does)

open import Data.Empty using (⊥)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Product using (proj₂)
open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)

open import Shared.Ordinals.Cantor as Cantor using (_<_; lt; normal)
open import Shared.Evaluation.Decision as Decision using (value; sound)
open import Base.Ordinals.Exact as Exact using (ν; ω-tower; ωᵀ; is-notation; ordered; tower-of)
open import Shared.ProofTheory.Notations as Notations using (ωᵗ; Notation-order)
open import Base.Programs.ProgramOrder as ProgramOrder using (Program-below; put)
open import Base.Ordinals.UpperBound as UpperBound using (_⟨_,_⟩; pair-at)
open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Semantics.Semantics Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥) using (Env; ⟦_⟧; ⟦_⟧ᵗ; _▹_; embed-sem; weaken-sem; subst-sem)
open import Base.Ordinals.Exact as Exact using (continues; below; beyond; notation; continues-atom; continues-pair; below-pair)
open import Base.Ordinals.Exact as Exact using (notation-atom; notation-left; notation-right; notation-bound; beyond-complete)
open import Base.Programs.Passed as Passed using (both-true; is)
open import Base.Programs.Programs as Programs
open import Shared.Kernel.Syntax as Syntax hiding (subst)

-- The program, asked to check a tag on a payload.
asked′ : Tree → Tree → Tree
asked′ tag payload = (PROGRAM ∙ (tag ∙ payload)) ∙ Nil

private
  variable
    k : Tree
    n m : ℕ
    x y b a p l r d w wl c : Tree

  look : ∀ {k env code v} → value k env code ≡ just v → Evalᵣ k env code v
  look {k} {env} {code} = sound k env code

  -- Into the check the tag asks for.

  enter-N : Evalᵣ k (TN ∙ p ∙ PROGRAM ∙ (TN ∙ p) ∙ asked′ TN p) checkN Nil → Evalᵣ k (asked′ TN p) BODY Nil
  enter-N e = split-pair (look refl) (split-pair (look refl) (eq-same (look refl) quote′ e))

  enter-L : Evalᵣ k (TL ∙ p ∙ PROGRAM ∙ (TL ∙ p) ∙ asked′ TL p) checkL Nil → Evalᵣ k (asked′ TL p) BODY Nil
  enter-L e =
    split-pair (look refl) (split-pair (look refl) (eq-different (look refl) quote′ (λ ()) (eq-same (look refl) quote′ e)))

  enter-A : Evalᵣ k (TA ∙ p ∙ PROGRAM ∙ (TA ∙ p) ∙ asked′ TA p) checkA Nil → Evalᵣ k (asked′ TA p) BODY Nil
  enter-A e =
    split-pair (look refl) (split-pair (look refl) (eq-different (look refl) quote′ (λ ())
      (eq-different (look refl) quote′ (λ ()) (eq-same (look refl) quote′ e))))

  enter-E : Evalᵣ k (TE ∙ p ∙ PROGRAM ∙ (TE ∙ p) ∙ asked′ TE p) checkE Nil → Evalᵣ k (asked′ TE p) BODY Nil
  enter-E e =
    split-pair (look refl) (split-pair (look refl) (eq-different (look refl) quote′ (λ ())
      (eq-different (look refl) quote′ (λ ()) (eq-different (look refl) quote′ (λ ()) e))))

  -- The checks, one step each.

  E-here : ∀ p → Evalᵣ k (asked′ TE (p ∙ p)) BODY Nil
  E-here p = enter-E (split-pair (look refl) (eq-same (look refl) (look refl) quote′))

  E-on : Evalᵣ (numeral n) (asked′ TE (p ∙ l)) BODY Nil → l ∙ r ≢ p
    → Evalᵣ (numeral (suc n)) (asked′ TE (p ∙ (l ∙ r))) BODY Nil
  E-on e ne =
    enter-E (split-pair (look refl) (eq-different (look refl) (look refl) ne (split-pair (look refl)
      (app (look refl) (look refl) e))))

  L-here : ∀ x a → Evalᵣ k (asked′ TL (x ∙ ((x ∙ a) ∙ Nil))) BODY Nil
  L-here x a =
    enter-L (split-pair (look refl) (split-pair (look refl) (split-pair (look refl)
      (split-atom (look refl) (λ _ _ ()) (eq-same (look refl) (look refl) quote′)))))

  L-left : Evalᵣ (numeral n) (asked′ TL (x ∙ (b ∙ w))) BODY Nil
    → Evalᵣ (numeral (suc n)) (asked′ TL (x ∙ ((b ∙ a) ∙ (Nil ∙ w)))) BODY Nil
  L-left e =
    enter-L (split-pair (look refl) (split-pair (look refl) (split-pair (look refl) (split-pair (look refl)
      (split-atom (look refl) (λ _ _ ()) (app (look refl) (look refl) e))))))

  L-after : Evalᵣ (numeral n) (asked′ TA (x ∙ (b ∙ (a ∙ w)))) BODY Nil
    → Evalᵣ (numeral (suc n)) (asked′ TL (x ∙ ((b ∙ a) ∙ ((Nil ∙ Nil) ∙ w)))) BODY Nil
  L-after e =
    enter-L (split-pair (look refl) (split-pair (look refl) (split-pair (look refl) (split-pair (look refl)
      (split-pair (look refl) (app (look refl) (look refl) e))))))

  A-here : Evalᵣ (numeral n) (asked′ TL (d ∙ (a ∙ wl))) BODY Nil
    → Evalᵣ (numeral (suc n)) (asked′ TA ((b ∙ d) ∙ (b ∙ (a ∙ (Nil ∙ wl))))) BODY Nil
  A-here e =
    enter-A (split-pair (look refl) (split-pair (look refl) (split-pair (look refl) (split-pair (look refl)
      (split-pair (look refl) (split-atom (look refl) (λ _ _ ())
        (eq-same (eq-same (look refl) (look refl) quote′) quote′ (app (look refl) (look refl) e))))))))

  A-on : Evalᵣ (numeral n) (asked′ TA (l ∙ (b ∙ (a ∙ (c ∙ wl))))) BODY Nil
    → Evalᵣ (numeral (suc n)) (asked′ TA ((l ∙ r) ∙ (b ∙ (a ∙ ((Nil ∙ c) ∙ wl))))) BODY Nil
  A-on e =
    enter-A (split-pair (look refl) (split-pair (look refl) (split-pair (look refl) (split-pair (look refl)
      (split-pair (look refl) (split-pair (look refl) (app (look refl) (look refl) e)))))))

  N-nil : Evalᵣ k (asked′ TN (Nil ∙ Nil)) BODY Nil
  N-nil = enter-N (split-pair (look refl) (split-atom (look refl) (λ _ _ ()) (eq-same (look refl) quote′ quote′)))

  -- A notation b ∙ a, given that b and a are, and the evaluation that
  -- a comes no later than the last exponent of b.
  N-pair :
    ∀ {w₁ w₂ w₃} → Evalᵣ k (asked′ TN (b ∙ w₁)) BODY Nil → Evalᵣ k (asked′ TN (a ∙ w₂)) BODY Nil
    → Evalᵣ (Succ k) (w₂ ∙ w₃ ∙ w₁ ∙ (w₂ ∙ w₃) ∙ b ∙ a ∙ (b ∙ a) ∙ (w₁ ∙ (w₂ ∙ w₃)) ∙ TN
        ∙ ((b ∙ a) ∙ (w₁ ∙ (w₂ ∙ w₃))) ∙ PROGRAM ∙ (TN ∙ ((b ∙ a) ∙ (w₁ ∙ (w₂ ∙ w₃))))
        ∙ asked′ TN ((b ∙ a) ∙ (w₁ ∙ (w₂ ∙ w₃))))
        (CSplit (CVar (numeral 4))
          (CSplit (CVar (numeral 3))
            (CApp (CVar (numeral 14)) (CPair (CVar (numeral 14)) (CPair (CQuote TL)
              (CPair (CVar (numeral 9)) (CPair (CVar (numeral 3)) (CVar (numeral 1)))))))
            (CEq (CVar (numeral 7)) (CVar (numeral 1)) (CQuote Nil) (atom "Stuck")))
          (CQuote Nil))
        Nil
    → Evalᵣ (Succ k) (asked′ TN ((b ∙ a) ∙ (w₁ ∙ (w₂ ∙ w₃)))) BODY Nil
  N-pair e₁ e₂ e₃ =
    enter-N (split-pair (look refl) (split-pair (look refl) (split-pair (look refl) (split-pair (look refl)
      (eq-same (app (look refl) (look refl) e₁) quote′ (eq-same (app (look refl) (look refl) e₂) quote′ e₃))))))

  either : ∀ a {b} → a ∨ b ≡ true → a ≡ true ⊎ b ≡ true
  either true _ = inj₁ refl
  either false e = inj₂ e

  moved-to : ∀ {t} → Evalᵣ (numeral n) (asked′ TE (p ∙ p)) BODY Nil → t ≡ p
    → Evalᵣ (numeral n) (asked′ TE (p ∙ t)) BODY Nil
  moved-to e refl = e

  first : ∀ i j → i ≤ i ⊔ j ⊔ m
  first i j = ≤-trans (m≤m⊔n i j) (m≤m⊔n _ _)

  second : ∀ i j → j ≤ i ⊔ j ⊔ m
  second i j = ≤-trans (m≤n⊔m i j) (m≤m⊔n _ _)

-- What `Exact` reads the atoms of the order as, the program checks.

E-complete : ∀ p x → continues p x ≡ true → Σ[ n ∈ ℕ ] Evalᵣ (numeral n) (asked′ TE (p ∙ x)) BODY Nil
E-complete p (atom s) h with continues-atom p (atom s) h
... | inj₁ e = 0 , moved-to (E-here p) e
... | inj₂ (_ , _ , ())
E-complete p (l ∙ r) h with continues-pair p l r h
... | inj₁ e = 0 , moved-to (E-here p) e
... | inj₂ c with (l ∙ r) ≟ᵗʳᵉᵉ p
...   | yes e = 0 , moved-to (E-here p) e
...   | no ne with E-complete p l c
...     | n , e = suc n , E-on e ne

mutual
  L-complete : ∀ x y → below x y ≡ true → Σ[ n ∈ ℕ ] Σ[ w ∈ Tree ] Evalᵣ (numeral n) (asked′ TL (x ∙ (y ∙ w))) BODY Nil
  L-complete x (atom _) ()
  L-complete x (b ∙ a) h with below-pair x b a h
  ... | inj₁ l with L-complete x b l
  ...   | n , w , e = suc n , Nil ∙ w , L-left e
  L-complete x (b ∙ a) h | inj₂ (inj₁ refl) = 0 , Nil , L-here x a
  L-complete x (b ∙ a) h | inj₂ (inj₂ (c , ca , cx)) with A-complete b a x (beyond-complete b a c x ca cx)
  ... | n , c′ , wl , e = suc n , (Nil ∙ Nil) ∙ (c′ ∙ wl) , L-after e

  A-complete :
    ∀ b a x → beyond b a x ≡ true
    → Σ[ n ∈ ℕ ] Σ[ c ∈ Tree ] Σ[ wl ∈ Tree ] Evalᵣ (numeral n) (asked′ TA (x ∙ (b ∙ (a ∙ (c ∙ wl))))) BODY Nil
  A-complete b a (atom _) ()
  A-complete b a (l ∙ r) h with either (does (l ≟ᵗʳᵉᵉ b) ∧ below r a) h
  ... | inj₂ e with A-complete b a l e
  ...   | n , c , wl , e′ = suc n , Nil ∙ c , wl , A-on e′
  A-complete b a (l ∙ r) h | inj₁ e with both-true (does (l ≟ᵗʳᵉᵉ b)) e
  ... | lb , ra with is (l ≟ᵗʳᵉᵉ b) lb
  ...   | refl with L-complete r a ra
  ...     | n , wl , e′ = suc n , Nil , wl , A-here e′

N-complete : ∀ x → notation x ≡ true → Σ[ n ∈ ℕ ] Σ[ w ∈ Tree ] Evalᵣ (numeral n) (asked′ TN (x ∙ w)) BODY Nil
N-complete (atom s) h with notation-atom (atom s) h
... | inj₁ refl = 0 , Nil , N-nil
... | inj₂ (_ , _ , ())
N-complete (b ∙ a) h
  with N-complete b (notation-left b a h) | N-complete a (notation-right b a h) | notation-bound b a h
... | n₁ , w₁ , e₁ | n₂ , w₂ , e₂ | inj₁ refl =
  suc (n₁ ⊔ n₂ ⊔ 0) , w₁ ∙ (w₂ ∙ Nil) ,
    N-pair (raise (first n₁ n₂) e₁) (raise (second n₁ n₂) e₂) (split-atom (look refl) (λ _ _ ()) quote′)
... | n₁ , w₁ , e₁ | n₂ , w₂ , e₂ | inj₂ (b′ , a′ , refl , inj₁ refl) =
  suc (n₁ ⊔ n₂ ⊔ 0) , w₁ ∙ (w₂ ∙ Nil) ,
    N-pair (raise (first n₁ n₂) e₁) (raise (second n₁ n₂) e₂)
      (split-pair (look refl) (split-atom (look refl) (λ _ _ ()) (eq-same (look refl) (look refl) quote′)))
... | n₁ , w₁ , e₁ | n₂ , w₂ , e₂ | inj₂ (b′ , a′ , refl , inj₂ l) with L-complete a a′ l
...   | n₃ , wl , e₃ =
  suc (n₁ ⊔ n₂ ⊔ n₃) , w₁ ∙ (w₂ ∙ (Nil ∙ wl)) ,
    N-pair (raise (first n₁ n₂) e₁) (raise (second n₁ n₂) e₂)
      (split-pair (look refl) (split-pair (look refl) (app (look refl) (look refl) (raise (m≤n⊔m (n₁ ⊔ n₂) n₃) e₃))))

-- So the formulas of the program's relations are true of the notations,
-- with evaluation as the relation it is.

private
  ww : ∀ {i} (x : Tm i) η u v → ⟦ weaken (weaken x) ⟧ᵗ (η ▹ u ▹ v) ≡ ⟦ x ⟧ᵗ η
  ww x η u v = trans (weaken-sem (weaken x) (η ▹ u) v) (weaken-sem x η u)

  asked-sem : ∀ {i} tag (t : Tm i) η → ⟦ asked tag t ⟧ᵗ η ≡ asked′ tag (⟦ t ⟧ᵗ η)
  asked-sem tag t η rewrite embed-sem PROGRAM η | embed-sem tag η = refl

N-true : ∀ {i} (x : Tm i) η → notation (⟦ x ⟧ᵗ η) ≡ true → ⟦ Nᵖ x ⟧ η
N-true x η h with N-complete (⟦ x ⟧ᵗ η) h
... | n , w , e =
  numeral n , w ,
    subst₂ (λ ρ c → Evalᵣ (numeral n) ρ c Nil)
      (sym (trans (asked-sem TN (weaken (weaken x) ∙ var (bound 0F)) (η ▹ numeral n ▹ w))
        (cong (λ t → asked′ TN (t ∙ w)) (ww x η (numeral n) w))))
      (sym (embed-sem BODY (η ▹ numeral n ▹ w))) e

L-true : ∀ {i} (x y : Tm i) η → below (⟦ x ⟧ᵗ η) (⟦ y ⟧ᵗ η) ≡ true → ⟦ Lᵖ x y ⟧ η
L-true x y η h with L-complete (⟦ x ⟧ᵗ η) (⟦ y ⟧ᵗ η) h
... | n , w , e =
  numeral n , w ,
    subst₂ (λ ρ c → Evalᵣ (numeral n) ρ c Nil)
      (sym (trans (asked-sem TL (weaken (weaken x) ∙ (weaken (weaken y) ∙ var (bound 0F))) (η ▹ numeral n ▹ w))
        (cong₂ (λ s t → asked′ TL (s ∙ (t ∙ w))) (ww x η (numeral n) w) (ww y η (numeral n) w))))
      (sym (embed-sem BODY (η ▹ numeral n ▹ w))) e

private
  tower-sem : ∀ {i} k (η : Env i) → ⟦ ωᵗ k ⟧ᵗ η ≡ ωᵀ k
  tower-sem zero η = refl
  tower-sem (suc k) η = cong (Nil ∙_) (tower-sem k η)

-- The ordinals below ω_k are laid in order along the program's order
-- below ω_k.
laid-program : ∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Program-below k ⟨ ν β , ν γ ⟩ ⟧ η
laid-program k η {β} {γ} (lt p) (lt q) =
  proj₂ (subst-sem (pair-at (ν β) (ν γ)) (Program-below k) η)
    ( N-true (var (bound 0F)) η′ (subst (λ v → notation v ≡ true) (sym (embed-sem (ν β) η)) (is-notation (normal β)))
    , N-true (var (bound 1F)) η′ (subst (λ v → notation v ≡ true) (sym (embed-sem (ν γ) η)) (is-notation (normal γ)))
    , L-true (var (bound 0F)) (var (bound 1F)) η′
        (subst₂ (λ u v → below u v ≡ true) (sym (embed-sem (ν β) η)) (sym (embed-sem (ν γ) η)) (ordered p))
    , L-true (var (bound 1F)) (ωᵗ k) η′
        (subst₂ (λ u v → below u v ≡ true) (sym (embed-sem (ν γ) η)) (sym (tower-sem k η′))
          (subst (λ v → below (ν γ) v ≡ true) (tower-of k) (ordered q))))
  where
    η′ : Env 2
    η′ x = ⟦ pair-at (ν β) (ν γ) x ⟧ᵗ η

-- And all the ordinals below ε₀ along the whole of it.
laid-whole : ∀ η {β γ} → β < γ → ⟦ put Notation-order ⟨ ν β , ν γ ⟩ ⟧ η
laid-whole η {β} {γ} (lt p) =
  proj₂ (subst-sem (pair-at (ν β) (ν γ)) (put Notation-order) η)
    ( N-true (var (bound 0F)) η′ (subst (λ v → notation v ≡ true) (sym (embed-sem (ν β) η)) (is-notation (normal β)))
    , N-true (var (bound 1F)) η′ (subst (λ v → notation v ≡ true) (sym (embed-sem (ν γ) η)) (is-notation (normal γ)))
    , L-true (var (bound 0F)) (var (bound 1F)) η′
        (subst₂ (λ u v → below u v ≡ true) (sym (embed-sem (ν β) η)) (sym (embed-sem (ν γ) η)) (ordered p)))
  where
    η′ : Env 2
    η′ x = ⟦ pair-at (ν β) (ν γ) x ⟧ᵗ η
