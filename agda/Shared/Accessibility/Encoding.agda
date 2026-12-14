{-# OPTIONS --safe #-}

module Shared.Accessibility.Encoding where

open import Data.Empty using (⊥)
open import Data.Integer using (+_)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Evaluation.Evaluation
open import Shared.Kernel.Syntax
open import Shared.Semantics.Model using (Memberᴹ)
open import Shared.Semantics.Types

private
  variable
    s x y i r k t : Tree

  ask : Tree
  ask = CApp (CVar (numeral 1)) (CPair (CVar (numeral 2)) (CVar Zero))

  enter : ∀ {ρ} → Evalᵣ k Nil (CApp (CQuote s) (CQuote (x ∙ i))) r →
          Evalᵣ k (i ∙ s ∙ x ∙ ρ) ask r
  enter (app quote′ quote′ p) =
    app (var-there var-here) (pair (var-there (var-there var-here)) var-here) p

  leave : ∀ {ρ} → Evalᵣ k (i ∙ s ∙ x ∙ ρ) ask r →
          Evalᵣ k Nil (CApp (CQuote s) (CQuote (x ∙ i))) r
  leave (app (var-there var-here) (pair (var-there (var-there var-here)) var-here) p) =
    app quote′ quote′ p

  triple : Tree → Tree → Tree → Tree
  triple a b c = CPair a (CPair b (CPair c (CQuote Nil)))

  -- After splitting: child, payload, key, step, parent, saved body.
  emit : Tree
  emit = triple (CQuote (atom "Isect")) (CQuote TTree)
           (triple (CQuote (atom "Clo")) (triple (CVar (numeral 3)) (CVar Zero) saved) saved)
    where
      saved = CVar (numeral 5)

  body : Tree
  body = CSplit ask emit (CQuote TNat)

build : Tree
build = Clo Nil (CSplit (CVar Zero)
  (triple (CQuote (atom "Isect")) (CQuote TTree)
    (CLam (triple (CVar Zero) (CVar (numeral 1)) (CQuote body)) body))
  (CQuote TNat))

module Graph (step : Tree) where
  Edge : Tree → Tree → Set
  Edge y x = ∃ λ i → ∃ λ t → step · (x ∙ i) ⇓ (y ∙ t)

  TotalAt : Tree → Set
  TotalAt x = ∀ i → ∃ λ r → step · (x ∙ i) ⇓ r

  data Ready (x : Tree) : Set where
    ready : TotalAt x → (∀ {y} → Edge y x → Ready y) → Ready x

  accessible : Ready x → Acc Edge x
  accessible (ready _ children) = acc λ e → accessible (children e)

  cycle : Edge x x → ¬ Ready x
  cycle e (ready _ children) = cycle e (children e)

  complete : (∀ x → TotalAt x) → Acc Edge x → Ready x
  complete total (acc children) = ready (total _) λ e → complete total (children e)

  family : Tree → Tree
  family x = Clo (step ∙ x ∙ body ∙ Nil) body

  node : Tree → Tree
  node x = TIsect TTree (family x)

  builds : ∀ x → build · (step ∙ x) ⇓ node x
  builds x = Succ Zero , app quote′ quote′ (split-pair var-here
    (pair quote′ (pair quote′ (pair
      (lam (pair var-here (pair (var-there var-here) (pair quote′ quote′)))) quote′))))

  branch : step · (x ∙ i) ⇓ (y ∙ t) → family x · i ⇓ node y
  branch {x} {i} {y} {t} (k , p) = Succ k , app quote′ quote′ (split-pair (enter p) output)
    where
      env = y ∙ t ∙ i ∙ step ∙ x ∙ body ∙ Nil

      program : Evalᵣ k env (CVar (numeral 3)) step
      program = var-there (var-there (var-there var-here))

      saved : Evalᵣ k env (CVar (numeral 5)) body
      saved = var-there (var-there (var-there (var-there (var-there var-here))))

      output : Evalᵣ k env emit (node y)
      output = pair quote′ (pair quote′ (pair (pair quote′ (pair
        (pair program (pair var-here (pair saved quote′))) (pair saved quote′))) quote′))

  leaf : ∀ {a} → step · (x ∙ i) ⇓ atom a → family x · i ⇓ TNat
  leaf (k , p) = Succ k , app quote′ quote′ (split-atom (enter p) (λ _ _ ()) quote′)

  ran : family x · i ⇓ r → ∃ λ v → step · (x ∙ i) ⇓ v
  ran (Succ k , app quote′ quote′ (split-pair p _)) = _ , k , leave p
  ran (Succ k , app quote′ quote′ (split-atom p _ _)) = _ , k , leave p

  module AtLevel (n : ℕ) where
    open OfLevel n
    open At

    Formed : Tree → Set
    Formed x = Ty (node x) (node x)

    form : Ready x → Formed x
    form {x} (ready total children) = binder isect tree fibres
      where
        fibres : Fam tree (family x) (family x)
        fibres i .i refl with total i
        ... | atom _ , p = both (leaf p) (leaf p) nat
        ... | y ∙ t , p = both (branch p) (branch p) (form (children (i , t , p)))

    private
      descend : ∀ {A B} x → A ≡ node x → Ty A B → Ready x
      descend x refl (binder isect tree fibres) =
        ready (λ i → ran (onˡ (fibres i i refl))) λ where
          (i , t , p) → descend _ (⇓-deterministic (onˡ (fibres i i refl)) (branch p))
                                  (ty (fibres i i refl))

    invert : Formed x → Ready x
    invert = descend _ refl

    formation : (∀ x → TotalAt x) → ∀ x → (Acc Edge x → Formed x) × (Formed x → Acc Edge x)
    formation total x = (λ p → form (complete total p)) , (λ p → accessible (invert p))

    private
      include : ∀ {a b} (p : Ready x) → Natural a b → El (form p) a b
      include (ready total children) m i .i refl with total i
      ... | atom _ , p = m
      ... | y ∙ t , p = include (children (i , t , p)) m

      extract : ∀ {a b} (p : Ready x) → El (form p) a b → Natural a b
      extract (ready total children) e with total Nil | e Nil Nil refl
      ... | atom _ , p | m = m
      ... | y ∙ t , p | m = extract (children (Nil , t , p)) m

    members : ∀ {a b} (p : Formed x) → (Natural a b → El p a b) × (El p a b → Natural a b)
    members p =
      let r = invert p
      in (λ m → uv (form r) p (include r m)) , (λ e → extract r (uv p (form r) e))

    membership : (∀ x → TotalAt x) → ∀ x a b →
      (Acc Edge x × Natural a b → Memberᴹ (+ n) (node x) a b) ×
      (Memberᴹ (+ n) (node x) a b → Acc Edge x × Natural a b)
    membership total x a b = to , from
      where
        to : Acc Edge x × Natural a b → Memberᴹ (+ n) (node x) a b
        to (acc-x , m) = let p = form (complete total acc-x) in p , proj₁ (members p) m

        from : Memberᴹ (+ n) (node x) a b → Acc Edge x × Natural a b
        from (p , e) = accessible (invert p) , proj₂ (members p) e

    no-infinite-path : ∀ (path : ℕ → Tree) → (∀ i → Edge (path (suc i)) (path i)) →
                       ¬ Formed (path 0)
    no-infinite-path path edges p = go 0 (accessible (invert p))
      where
        go : ∀ i → Acc Edge (path i) → ⊥
        go i (acc down) = go (suc i) (down (edges i))

    no-loop : Edge x x → ¬ Formed x
    no-loop {x} e = no-infinite-path (λ _ → x) (λ _ → e)
