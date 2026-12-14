{-# OPTIONS --safe #-}

-- What evaluation means: the least relation closed under the clauses of
-- the predicate. Code has at most one value, and the evaluator returns it.
module Shared.Evaluation.Evaluation where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′; m≤m⊔n; m≤n⊔m; ≤-trans)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; does)

open import Shared.Evaluation.Evaluator as Evaluator
open import Shared.Kernel.Syntax as Syntax

private
  variable
    k r a b e f s t u v x y n : Tree

-- One way of evaluating for each clause of the predicate.
data Evalᵣ : Tree → Tree → Tree → Tree → Set where
  var-here : Evalᵣ k (u ∙ r) (CVar Zero) u
  var-there : Evalᵣ k r (CVar n) v → Evalᵣ k (u ∙ r) (CVar (Succ n)) v
  quote′ : Evalᵣ k r (CQuote v) v
  pair : Evalᵣ k r a x → Evalᵣ k r b y → Evalᵣ k r (CPair a b) (x ∙ y)
  lam : Evalᵣ k r e s → Evalᵣ k r (CLam e b) (Clo s b)
  app : Evalᵣ k r f (Clo s b) → Evalᵣ k r a u → Evalᵣ k (u ∙ s) b v → Evalᵣ (Succ k) r (CApp f a) v
  let′ : Evalᵣ k r a u → Evalᵣ k (u ∙ r) b v → Evalᵣ k r (CLet a b) v
  split-pair : Evalᵣ k r s (x ∙ y) → Evalᵣ k (x ∙ y ∙ r) a v → Evalᵣ k r (CSplit s a b) v
  split-atom : Evalᵣ k r s u → (∀ x y → u ≢ x ∙ y) → Evalᵣ k r b v → Evalᵣ k r (CSplit s a b) v
  eq-same : Evalᵣ k r a x → Evalᵣ k r b x → Evalᵣ k r t v → Evalᵣ k r (CEq a b t e) v
  eq-different : Evalᵣ k r a x → Evalᵣ k r b y → x ≢ y → Evalᵣ k r e v → Evalᵣ k r (CEq a b t e) v

-- The value does not depend on the depth.
deterministic : ∀ {k k′ v v′} {code : Tree} → Evalᵣ k r code v → Evalᵣ k′ r code v′ → v ≡ v′
deterministic var-here var-here = refl
deterministic (var-there p) (var-there q) = deterministic p q
deterministic quote′ quote′ = refl
deterministic (pair p₁ p₂) (pair q₁ q₂) with deterministic p₁ q₁ | deterministic p₂ q₂
... | refl | refl = refl
deterministic (lam p) (lam q) with deterministic p q
... | refl = refl
deterministic (app p₁ p₂ p₃) (app q₁ q₂ q₃) with deterministic p₁ q₁ | deterministic p₂ q₂
... | refl | refl = deterministic p₃ q₃
deterministic (let′ p₁ p₂) (let′ q₁ q₂) with deterministic p₁ q₁
... | refl = deterministic p₂ q₂
deterministic (split-pair p₁ p₂) (split-pair q₁ q₂) with deterministic p₁ q₁
... | refl = deterministic p₂ q₂
deterministic (split-pair p₁ p₂) (split-atom q₁ atomic q₂) = ⊥-elim (atomic _ _ (deterministic q₁ p₁))
deterministic (split-atom p₁ atomic p₂) (split-pair q₁ q₂) = ⊥-elim (atomic _ _ (deterministic p₁ q₁))
deterministic (split-atom p₁ _ p₂) (split-atom q₁ _ q₂) = deterministic p₂ q₂
deterministic (eq-same p₁ p₂ p₃) (eq-same q₁ q₂ q₃) = deterministic p₃ q₃
deterministic (eq-same p₁ p₂ p₃) (eq-different q₁ q₂ differ q₃) =
  ⊥-elim (differ (trans (sym (deterministic p₁ q₁)) (deterministic p₂ q₂)))
deterministic (eq-different p₁ p₂ differ p₃) (eq-same q₁ q₂ q₃) =
  ⊥-elim (differ (trans (deterministic p₁ q₁) (sym (deterministic p₂ q₂))))
deterministic (eq-different p₁ p₂ _ p₃) (eq-different q₁ q₂ _ q₃) = deterministic p₃ q₃

-- What evaluates at a depth evaluates at any greater.

deeper : ∀ {code} → Evalᵣ k r code v → Evalᵣ (Succ k) r code v
deeper var-here = var-here
deeper (var-there p) = var-there (deeper p)
deeper quote′ = quote′
deeper (pair p q) = pair (deeper p) (deeper q)
deeper (lam p) = lam (deeper p)
deeper (app p q body) = app (deeper p) (deeper q) (deeper body)
deeper (let′ p q) = let′ (deeper p) (deeper q)
deeper (split-pair p q) = split-pair (deeper p) (deeper q)
deeper (split-atom p atomic q) = split-atom (deeper p) atomic (deeper q)
deeper (eq-same p q then) = eq-same (deeper p) (deeper q) (deeper then)
deeper (eq-different p q differ else) = eq-different (deeper p) (deeper q) differ (deeper else)

private
  raise′ : ∀ {i j code} → i ≤′ j → Evalᵣ (numeral i) r code v → Evalᵣ (numeral j) r code v
  raise′ ≤′-refl p = p
  raise′ (≤′-step le) p = deeper (raise′ le p)

raise : ∀ {i j code} → i ≤ j → Evalᵣ (numeral i) r code v → Evalᵣ (numeral j) r code v
raise le = raise′ (≤⇒≤′ le)

-- The evaluator.

private
  variable
    A B : Set

  -- The steps are given, or nothing says what they are.
  bound-by :
    ∀ (m : Run A) (g : A → Run B) steps {result}
    → (m >>= g) steps ≡ just result
    → Σ[ x ∈ A ] Σ[ left ∈ ℕ ] (m steps ≡ just (x , left)) × (g x left ≡ just result)
  bound-by m g steps eq with m steps
  ... | just (x , left) = x , left , refl , eq

  Same : Bool → Tree → Tree → Set
  Same true x y = x ≡ y
  Same false x y = x ≢ y

  same-atoms : ∀ {s t} (decided : Dec (s ≡ t)) → Same (does decided) (atom s) (atom t)
  same-atoms (yes refl) = refl
  same-atoms (no ne) = λ { refl → ne refl }

  same-pairs : ∀ same {l l′ r r′} → l ≡ l′ → Same same r r′ → Same same (l ∙ r) (l′ ∙ r′)
  same-pairs true refl refl = refl
  same-pairs false refl ne = λ { refl → ne refl }

  equal-sound : ∀ x y steps {same left} → equal x y steps ≡ just (same , left) → Same same x y
  equal-sound (atom s) (atom t) steps eq with bound-by tick _ steps eq
  ... | _ , _ , _ , refl = same-atoms (s ≟ˢ t)
  equal-sound (atom _) (_ ∙ _) steps eq with bound-by tick _ steps eq
  ... | _ , _ , _ , refl = λ ()
  equal-sound (_ ∙ _) (atom _) steps eq with bound-by tick _ steps eq
  ... | _ , _ , _ , refl = λ ()
  equal-sound (l ∙ r) (l′ ∙ r′) steps eq with bound-by tick _ steps eq
  ... | _ , s₁ , _ , eq′ with bound-by (equal l l′) _ s₁ eq′
  ... | true , s₂ , eqˡ , eqʳ = same-pairs _ (equal-sound l l′ s₁ eqˡ) (equal-sound r r′ s₂ eqʳ)
  ... | false , s₂ , eqˡ , refl = λ { refl → equal-sound l l′ s₁ eqˡ refl }

  lookup-sound : ∀ env i → lookupVar env i ≡ just v → Evalᵣ k env (CVar i) v
  lookup-sound (u ∙ env) i eq with index i
  lookup-sound (u ∙ env) .Zero refl | isZero = var-here
  lookup-sound (u ∙ env) .(Succ i) eq | isSucc i = var-there (lookup-sound env i eq)

  found-sound :
    ∀ env i steps {depth left}
    → found (lookupVar env i) steps ≡ just ((v , depth) , left)
    → Evalᵣ (numeral depth) env (CVar i) v
  found-sound env i steps eq with lookupVar env i in looked
  found-sound env i steps refl | just v = lookup-sound env i looked

  ⊔₁ : ∀ i j d → i ≤ i ⊔ j ⊔ d
  ⊔₁ i j d = ≤-trans (m≤m⊔n i j) (m≤m⊔n (i ⊔ j) d)

  ⊔₂ : ∀ i j d → j ≤ i ⊔ j ⊔ d
  ⊔₂ i j d = ≤-trans (m≤n⊔m i j) (m≤m⊔n (i ⊔ j) d)

  ⊔₃ : ∀ i j d → d ≤ i ⊔ j ⊔ d
  ⊔₃ i j d = m≤n⊔m (i ⊔ j) d

  mutual
    go-sound :
      ∀ nesting env code steps {depth left}
      → go nesting env code steps ≡ just ((v , depth) , left)
      → Evalᵣ (numeral depth) env code v
    go-sound (suc nesting) env code steps eq with bound-by tick _ steps eq
    ... | _ , s₁ , _ , eq′ = on-sound nesting env (form code) s₁ eq′

    on-sound :
      ∀ nesting env {code} (shape : Form code) steps {depth left}
      → on nesting env shape steps ≡ just ((v , depth) , left)
      → Evalᵣ (numeral depth) env code v
    on-sound nesting env (isVar i) steps eq = found-sound env i steps eq
    on-sound nesting env (isQuote v) steps refl = quote′
    on-sound nesting env (isPair l r) steps eq with bound-by (go nesting env l) _ steps eq
    ... | (x , i) , s₁ , eqˡ , eq′ with bound-by (go nesting env r) _ s₁ eq′
    ... | (y , j) , s₂ , eqʳ , refl =
      pair
        (raise (m≤m⊔n i j) (go-sound nesting env l steps eqˡ))
        (raise (m≤n⊔m i j) (go-sound nesting env r s₁ eqʳ))
    on-sound nesting env (isLam captured body) steps eq
      with bound-by (go nesting env captured) _ steps eq
    ... | (s , i) , s₁ , eq′ , refl = lam (go-sound nesting env captured steps eq′)
    on-sound nesting env (isApp f x) steps eq with bound-by (go nesting env f) _ steps eq
    ... | (function , i) , s₁ , eqᶠ , eq′ with bound-by (go nesting env x) _ s₁ eq′
    ... | (argument , j) , s₂ , eqˣ , eq″ =
      call-sound
        nesting
        (closure function)
        s₂
        (go-sound nesting env f steps eqᶠ)
        (go-sound nesting env x s₁ eqˣ)
        eq″
    on-sound nesting env (isLet x body) steps eq with bound-by (go nesting env x) _ steps eq
    ... | (u , i) , s₁ , eqˣ , eq′ with bound-by (go nesting (u ∙ env) body) _ s₁ eq′
    ... | (v , j) , s₂ , eqᵇ , refl =
      let′
        (raise (m≤m⊔n i j) (go-sound nesting env x steps eqˣ))
        (raise (m≤n⊔m i j) (go-sound nesting (u ∙ env) body s₁ eqᵇ))
    on-sound nesting env (isSplit scrutinee onPair onAtom) steps eq
      with bound-by (go nesting env scrutinee) _ steps eq
    ... | (s , i) , s₁ , eqˢ , eq′ with bound-by (branch nesting env s onPair onAtom) _ s₁ eq′
    ... | (v , j) , s₂ , eqᵇ , refl =
      branch-sound
        nesting
        env
        s
        s₁
        (m≤n⊔m i j)
        (raise (m≤m⊔n i j) (go-sound nesting env scrutinee steps eqˢ))
        eqᵇ
    on-sound nesting env (isEq l r same different) steps eq
      with bound-by (go nesting env l) _ steps eq
    ... | (x , i) , s₁ , eqˡ , eq′ with bound-by (go nesting env r) _ s₁ eq′
    ... | (y , j) , s₂ , eqʳ , eq″ with bound-by (equal x y) _ s₂ eq″
    ... | true , s₃ , eqᵉ , eq‴ with bound-by (go nesting env same) _ s₃ eq‴ | equal-sound x y s₂ eqᵉ
    ... | (v , d) , s₄ , eqᵛ , refl | refl =
      eq-same
        (raise (⊔₁ i j d) (go-sound nesting env l steps eqˡ))
        (raise (⊔₂ i j d) (go-sound nesting env r s₁ eqʳ))
        (raise (⊔₃ i j d) (go-sound nesting env same s₃ eqᵛ))
    on-sound nesting env (isEq l r same different) steps eq
      | (x , i) , s₁ , eqˡ , eq′
      | (y , j) , s₂ , eqʳ , eq″
      | false , s₃ , eqᵉ , eq‴
      with bound-by (go nesting env different) _ s₃ eq‴
    ... | (v , d) , s₄ , eqᵛ , refl =
      eq-different
        (raise (⊔₁ i j d) (go-sound nesting env l steps eqˡ))
        (raise (⊔₂ i j d) (go-sound nesting env r s₁ eqʳ))
        (equal-sound x y s₂ eqᵉ)
        (raise (⊔₃ i j d) (go-sound nesting env different s₃ eqᵛ))

    call-sound :
      ∀ nesting {function} (shape : Closure function) steps {env f x argument i j depth left}
      → Evalᵣ (numeral i) env f function
      → Evalᵣ (numeral j) env x argument
      → call nesting shape argument i j steps ≡ just ((v , depth) , left)
      → Evalᵣ (numeral depth) env (CApp f x) v
    call-sound nesting (isClo captured body) steps {argument = argument} {i = i} {j = j} p q eq
      with bound-by (go nesting (argument ∙ captured) body) _ steps eq
    ... | (v , d) , s₁ , eqᵇ , refl =
      app
        (raise (⊔₁ i j d) p)
        (raise (⊔₂ i j d) q)
        (raise (⊔₃ i j d) (go-sound nesting (argument ∙ captured) body steps eqᵇ))

    branch-sound :
      ∀ nesting env s steps {scrutinee onPair onAtom j depth left}
      → j ≤ depth
      → Evalᵣ (numeral depth) env scrutinee s
      → branch nesting env s onPair onAtom steps ≡ just ((v , j) , left)
      → Evalᵣ (numeral depth) env (CSplit scrutinee onPair onAtom) v
    branch-sound nesting env (atom _) steps {onAtom = onAtom} le p eq =
      split-atom p (λ x y ()) (raise le (go-sound nesting env onAtom steps eq))
    branch-sound nesting env (x ∙ y) steps {onPair = onPair} le p eq =
      split-pair p (raise le (go-sound nesting (x ∙ y ∙ env) onPair steps eq))

-- What the evaluator returns is an evaluation, at the depth it gives.
eval-sound :
  ∀ budget env code {depth}
  → eval budget env code ≡ just (v , depth)
  → Evalᵣ (numeral depth) env code v
eval-sound budget env code eq with go budget env code budget in ran
eval-sound budget env code refl | just ((v , depth) , left) = go-sound budget env code budget ran
