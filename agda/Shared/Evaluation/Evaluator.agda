{-# OPTIONS --safe #-}

-- The evaluator: Kernel.Eval.
--
-- There a step is spent before anything is evaluated, and that is what
-- ends it. Here the nesting of evaluations is bounded as well, by the
-- same number, which is what lets it be defined; an evaluation nested
-- that deep has no steps left to spend, so nothing changes.
module Shared.Evaluation.Evaluator where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe using () renaming (map to mapᴹ)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (does)

open import Shared.Kernel.Syntax as Syntax

private
  variable
    A B : Set

-- What code is, as far as the evaluator looks at it.
data Form : Tree → Set where
  isVar : ∀ k → Form (CVar k)
  isQuote : ∀ v → Form (CQuote v)
  isPair : ∀ l r → Form (CPair l r)
  isLam : ∀ captured body → Form (CLam captured body)
  isApp : ∀ f x → Form (CApp f x)
  isLet : ∀ x body → Form (CLet x body)
  isSplit : ∀ scrutinee onPair onAtom → Form (CSplit scrutinee onPair onAtom)
  isEq : ∀ l r same different → Form (CEq l r same different)
  isNone : ∀ {code} → Form code

form : ∀ code → Form code
form (CVar k) = isVar k
form (CQuote v) = isQuote v
form (CPair l r) = isPair l r
form (CLam captured body) = isLam captured body
form (CApp f x) = isApp f x
form (CLet x body) = isLet x body
form (CSplit scrutinee onPair onAtom) = isSplit scrutinee onPair onAtom
form (CEq l r same different) = isEq l r same different
form _ = isNone

data Index : Tree → Set where
  isZero : Index Zero
  isSucc : ∀ k → Index (Succ k)
  isNeither : ∀ {k} → Index k

index : ∀ k → Index k
index Zero = isZero
index (Succ k) = isSucc k
index _ = isNeither

data Closure : Tree → Set where
  isClo : ∀ captured body → Closure (Clo captured body)
  isNot : ∀ {v} → Closure v

closure : ∀ v → Closure v
closure (Clo captured body) = isClo captured body
closure _ = isNot

lookupVar : Tree → Tree → Maybe Tree
lookupVar (atom _) k = nothing
lookupVar (v ∙ env) k with index k
... | isZero = just v
... | isSucc k′ = lookupVar env k′
... | isNeither = nothing

-- With steps left to spend, and failing: stuck, or out of steps.
Run : Set → Set
Run A = ℕ → Maybe (A × ℕ)

return : A → Run A
return x steps = just (x , steps)

fail : Run A
fail steps = nothing

infixl 1 _>>=_

_>>=_ : Run A → (A → Run B) → Run B
(m >>= f) steps with m steps
... | nothing = nothing
... | just (x , left) = f x left

tick : Run ⊤
tick zero = nothing
tick (suc steps) = just (tt , steps)

equal : Tree → Tree → Run Bool
equal (atom s) (atom t) = tick >>= λ _ → return (does (s ≟ˢ t))
equal (atom _) (_ ∙ _) = tick >>= λ _ → return false
equal (_ ∙ _) (atom _) = tick >>= λ _ → return false
equal (l ∙ r) (l′ ∙ r′) =
  tick >>= λ _ → equal l l′ >>= λ same → if same then equal r r′ else return false

found : Maybe Tree → Run (Tree × ℕ)
found nothing = fail
found (just v) = return (v , 0)

mutual
  -- The value, and the deepest nesting of applications used to reach it.
  go : ℕ → Tree → Tree → Run (Tree × ℕ)
  go zero env code = fail
  go (suc nesting) env code = tick >>= λ _ → on nesting env (form code)

  on : ∀ {code} → ℕ → Tree → Form code → Run (Tree × ℕ)
  on nesting env (isVar k) = found (lookupVar env k)
  on nesting env (isQuote v) = return (v , 0)
  on nesting env (isPair l r) =
    go nesting env l >>= λ (x , i) → go nesting env r >>= λ (y , j) → return (x ∙ y , i ⊔ j)
  on nesting env (isLam captured body) =
    go nesting env captured >>= λ (r , i) → return (Clo r body , i)
  on nesting env (isApp f x) =
    go nesting env f >>= λ (function , i) →
      go nesting env x >>= λ (argument , j) → call nesting (closure function) argument i j
  on nesting env (isLet x body) =
    go nesting env x >>= λ (u , i) → go nesting (u ∙ env) body >>= λ (v , j) → return (v , i ⊔ j)
  on nesting env (isSplit scrutinee onPair onAtom) =
    go nesting env scrutinee >>= λ (s , i) →
      branch nesting env s onPair onAtom >>= λ (v , j) → return (v , i ⊔ j)
  on nesting env (isEq l r same different) =
    go nesting env l >>= λ (x , i) →
      go nesting env r >>= λ (y , j) →
        equal x y >>= λ eq →
          go nesting env (if eq then same else different) >>= λ (v , d) → return (v , i ⊔ j ⊔ d)
  on nesting env isNone = fail

  call : ∀ {function} → ℕ → Closure function → Tree → ℕ → ℕ → Run (Tree × ℕ)
  call nesting (isClo captured body) argument i j =
    go nesting (argument ∙ captured) body >>= λ (v , d) → return (v , suc (i ⊔ j ⊔ d))
  call nesting isNot argument i j = fail

  branch : ℕ → Tree → Tree → Tree → Tree → Run (Tree × ℕ)
  branch nesting env (atom _) onPair onAtom = go nesting env onAtom
  branch nesting env (x ∙ y) onPair onAtom = go nesting (x ∙ y ∙ env) onPair

eval : ℕ → Tree → Tree → Maybe (Tree × ℕ)
eval budget env code = mapᴹ proj₁ (go budget env code budget)
