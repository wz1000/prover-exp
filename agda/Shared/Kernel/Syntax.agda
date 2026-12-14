{-# OPTIONS --safe #-}

-- Trees, terms and formulas: Kernel.Tree, Kernel.Code and Kernel.Formula.
--
-- A tree held whole is the same tree, so trees here are just trees. The
-- hints of binders carry no meaning and are left out.
module Shared.Kernel.Syntax where

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.Integer using (ℤ)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_)
open import Data.String using (String)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Names as Names

private
  variable
    a b n : ℕ

data Tree : Set where
  atom : String → Tree
  _∙_ : Tree → Tree → Tree

-- A variable is bound, by the binder so many out, or is a name.
data Var (n : ℕ) : Set where
  bound : Fin n → Var n
  free : Name → Var n

data Tm (n : ℕ) : Set where
  atom : String → Tm n
  _∙_ : Tm n → Tm n → Tm n
  var : Var n → Tm n

infixr 6 _∙_

pattern Nil = atom "Nil"
pattern Zero = atom "Z"
pattern Succ k = atom "S" ∙ k

pattern CVar k = atom "Var" ∙ k ∙ Nil
pattern CQuote v = atom "Quote" ∙ v ∙ Nil
pattern CPair l r = atom "Pair" ∙ l ∙ r ∙ Nil
pattern CLam captured body = atom "Lam" ∙ captured ∙ body ∙ Nil
pattern CApp f x = atom "App" ∙ f ∙ x ∙ Nil
pattern CLet x body = atom "Let" ∙ x ∙ body ∙ Nil
pattern CSplit scrutinee onPair onAtom = atom "Split" ∙ scrutinee ∙ onPair ∙ onAtom ∙ Nil
pattern CEq l r same different = atom "Eq" ∙ l ∙ r ∙ same ∙ different ∙ Nil
pattern Clo captured body = atom "Clo" ∙ captured ∙ body ∙ Nil

pattern TNat = atom "Nat"
pattern TTree = atom "Tree"
pattern TPi domain family = atom "Pi" ∙ domain ∙ family ∙ Nil
pattern TIsect domain family = atom "Isect" ∙ domain ∙ family ∙ Nil
pattern TSigma domain family = atom "Sigma" ∙ domain ∙ family ∙ Nil
pattern TSet domain family = atom "Set" ∙ domain ∙ family ∙ Nil
pattern TId ty l r = atom "Id" ∙ ty ∙ l ∙ r ∙ Nil
pattern TUniverse level = atom "U" ∙ level ∙ Nil
pattern TRefl = atom "Refl"

numeral : ℕ → Tree
numeral zero = Zero
numeral (suc k) = Succ (numeral k)

embed : Tree → Tm n
embed (atom s) = atom s
embed (l ∙ r) = embed l ∙ embed r

-- Substitution, for bound variables and names alike.
sub : (Var a → Tm b) → Tm a → Tm b
sub σ (atom s) = atom s
sub σ (l ∙ r) = sub σ l ∙ sub σ r
sub σ (var x) = σ x

up : Var n → Var (suc n)
up (bound i) = bound (suc i)
up (free x) = free x

weaken : Tm n → Tm (suc n)
weaken = sub (λ x → var (up x))

data Pred : Set where
  Evaluates : Pred
  SameType : ℤ → Pred
  SameMember : ℤ → Pred

data Fm (n : ℕ) : Set where
  Equal : Tm n → Tm n → Fm n
  Atomic : Pred → List (Tm n) → Fm n
  Bot : Fm n
  And : Fm n → Fm n → Fm n
  Or : Fm n → Fm n → Fm n
  Imp : Fm n → Fm n → Fm n
  All : Fm (suc n) → Fm n
  Ex : Fm (suc n) → Fm n

pattern Eval k env code value = Atomic Evaluates (k ∷ env ∷ code ∷ value ∷ [])
pattern EqType level l r = Atomic (SameType level) (l ∷ r ∷ [])
pattern EqMember level ty l r = Atomic (SameMember level) (ty ∷ l ∷ r ∷ [])

subs : (Var a → Tm b) → List (Tm a) → List (Tm b)
subs σ [] = []
subs σ (t ∷ ts) = sub σ t ∷ subs σ ts

under : (Var a → Tm b) → Var (suc a) → Tm (suc b)
under σ (bound zero) = var (bound zero)
under σ (bound (suc i)) = weaken (σ (bound i))
under σ (free x) = weaken (σ (free x))

subst : (Var a → Tm b) → Fm a → Fm b
subst σ (Equal s t) = Equal (sub σ s) (sub σ t)
subst σ (Atomic p ts) = Atomic p (subs σ ts)
subst σ Bot = Bot
subst σ (And p q) = And (subst σ p) (subst σ q)
subst σ (Or p q) = Or (subst σ p) (subst σ q)
subst σ (Imp p q) = Imp (subst σ p) (subst σ q)
subst σ (All p) = All (subst (under σ) p)
subst σ (Ex p) = Ex (subst (under σ) p)

-- The term for the one bound variable; names stay.
at : Tm b → Var 1 → Tm b
at t (bound zero) = t
at t (free x) = var (free x)

instantiateWith : Tm b → Fm 1 → Fm b
instantiateWith t = subst (at t)

instantiate : Tm 0 → Fm 1 → Fm 0
instantiate = instantiateWith

-- The bound variable for a name; other names stay.
binding : Name → Var 0 → Tm 1
binding x (free y) with y ≟ⁿ x
... | yes _ = var (bound zero)
... | no _ = var (free y)

abstract′ : Name → Fm 0 → Fm 1
abstract′ x = subst (binding x)

-- The name is not free in the term, or the formula.
Freshᵗ : Name → Tm n → Set
Freshᵗ x (atom s) = ⊤
Freshᵗ x (l ∙ r) = Freshᵗ x l × Freshᵗ x r
Freshᵗ x (var (bound i)) = ⊤
Freshᵗ x (var (free y)) = y ≢ x

Freshˢ : Name → List (Tm n) → Set
Freshˢ x [] = ⊤
Freshˢ x (t ∷ ts) = Freshᵗ x t × Freshˢ x ts

Fresh : Name → Fm n → Set
Fresh x (Equal s t) = Freshᵗ x s × Freshᵗ x t
Fresh x (Atomic p ts) = Freshˢ x ts
Fresh x Bot = ⊤
Fresh x (And p q) = Fresh x p × Fresh x q
Fresh x (Or p q) = Fresh x p × Fresh x q
Fresh x (Imp p q) = Fresh x p × Fresh x q
Fresh x (All p) = Fresh x p
Fresh x (Ex p) = Fresh x p

-- The bound variable is not a pair, which for a tree means it is an atom.
notPair : Fm 1
notPair =
  All (All (Imp (Equal (var (bound (suc (suc zero)))) (var (bound (suc zero)) ∙ var (bound zero))) Bot))

-- The function, applied to the argument, gives the result.
applies : Tm n → Tm n → Tm n → Fm n
applies f x result =
  Ex (Eval (var (bound zero)) Nil (CApp (CQuote (weaken f)) (CQuote (weaken x))) (weaken result))
