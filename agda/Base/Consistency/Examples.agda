{-# OPTIONS --safe #-}

-- Some derivations, as the kernel's tests make them, and what soundness
-- says of them.
module Base.Consistency.Examples where

open import Data.Fin using (zero)
open import Data.Integer using (+_)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Base.Consistency.Consistency as Consistency
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Shared.Semantics.Model as Model
open import Shared.Kernel.Names as Names
open import Shared.Kernel.Rules as Rules
open import Shared.Kernel.Syntax as Syntax

private
  x y : Tm 0
  x = var (free (named "x"))
  y = var (free (named "y"))

  -- A function of one argument that captures nothing.
  lam : Tree → Tree
  lam body = CLam (CQuote Nil) body

  identity : Tree
  identity = lam (CVar Zero)

-- By induction: for an atom outright, and for a pair whatever is known
-- of its halves.
every-tree-equals-itself : [] ⊢ All (Equal (var (bound zero)) (var (bound zero)))
every-tree-equals-itself = induct (Equal (var (bound zero)) (var (bound zero))) forAtoms forPairs′
  where
    forAtoms = allI (named "x") [] (impI (instantiate x notPair) (refl′ x))
    forPairs′ =
      allI (named "x") [] (allI (named "y") [] (impI (Equal x x) (impI (Equal y y) (refl′ (x ∙ y)))))

-- By the first clause of the predicate.
the-numbers-are-a-type : [] ⊢ EqType (+ 0) TNat TNat
the-numbers-are-a-type =
  fold (SameType (+ 0)) (TNat ∷ TNat ∷ []) refl (orI1 (andI (refl′ TNat) (refl′ TNat)) _)

-- By running it.
the-identity-returns-its-argument :
  [] ⊢ Eval (embed (numeral 1)) Nil (embed (CApp identity (CQuote (atom "A")))) (atom "A")
the-identity-returns-its-argument = evalRun 5 Nil (CApp identity (CQuote (atom "A"))) refl

-- So in the model it does.
it-does : Evalᵣ (numeral 1) Nil (CApp identity (CQuote (atom "A"))) (atom "A")
it-does = sound the-identity-returns-its-argument .wherever (λ { (free _) → Nil }) []
