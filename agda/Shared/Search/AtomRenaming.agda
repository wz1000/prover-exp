{-# OPTIONS --safe #-}

module Shared.Search.AtomRenaming where

open import Data.Empty using (⊥-elim)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂)

open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil; CApp; CQuote)

record Renaming (ρ : String → String) : Set where
  field
    injective : ∀ {x y} → ρ x ≡ ρ y → x ≡ y
    nil-tag   : ρ "Nil"   ≡ "Nil"
    zero-tag  : ρ "Z"     ≡ "Z"
    succ-tag  : ρ "S"     ≡ "S"
    clo-tag   : ρ "Clo"   ≡ "Clo"
    var-tag   : ρ "Var"   ≡ "Var"
    quote-tag : ρ "Quote" ≡ "Quote"
    pair-tag  : ρ "Pair"  ≡ "Pair"
    lam-tag   : ρ "Lam"   ≡ "Lam"
    app-tag   : ρ "App"   ≡ "App"
    let-tag   : ρ "Let"   ≡ "Let"
    split-tag : ρ "Split" ≡ "Split"
    eq-tag    : ρ "Eq"    ≡ "Eq"

mapAtoms : (String → String) → Tree → Tree
mapAtoms ρ (atom s) = atom (ρ s)
mapAtoms ρ (x ∙ y) = mapAtoms ρ x ∙ mapAtoms ρ y

module Rename {ρ : String → String} (tags : Renaming ρ) where
  open Renaming tags

  tree : Tree → Tree
  tree = mapAtoms ρ

  private
    atom-eq : ∀ {x y} → Tree.atom x ≡ Tree.atom y → x ≡ y
    atom-eq refl = refl

    left : ∀ {x y u v : Tree} → x ∙ y ≡ u ∙ v → x ≡ u
    left refl = refl

    right : ∀ {x y u v : Tree} → x ∙ y ≡ u ∙ v → y ≡ v
    right refl = refl

    reflect : ∀ {x y} → tree x ≡ tree y → x ≡ y
    reflect {atom x} {atom y} e = cong atom (injective (atom-eq e))
    reflect {x ∙ y} {u ∙ v} e = cong₂ _∙_ (reflect (left e)) (reflect (right e))

    atomic : ∀ {x} → (∀ a b → x ≢ a ∙ b) → ∀ a b → tree x ≢ a ∙ b
    atomic {atom _} _ _ _ ()
    atomic {a ∙ b} h = ⊥-elim (h a b refl)

  run : ∀ {k r c v} → Evalᵣ k r c v → Evalᵣ k (tree r) (tree c) (tree v)
  run var-here rewrite var-tag | zero-tag | nil-tag = var-here
  run (var-there p) with run p
  ... | q rewrite var-tag | succ-tag | nil-tag = var-there q
  run quote′ rewrite quote-tag | nil-tag = quote′
  run (pair p q) rewrite pair-tag | nil-tag = pair (run p) (run q)
  run (lam p) rewrite lam-tag | clo-tag | nil-tag = lam (run p)
  run (app f a b) with run f
  ... | g rewrite app-tag | clo-tag | nil-tag = app g (run a) (run b)
  run (let′ p q) rewrite let-tag | nil-tag = let′ (run p) (run q)
  run (split-pair p q) rewrite split-tag | nil-tag = split-pair (run p) (run q)
  run (split-atom p h q) rewrite split-tag | nil-tag = split-atom (run p) (atomic h) (run q)
  run (eq-same p q t) rewrite eq-tag | nil-tag = eq-same (run p) (run q) (run t)
  run (eq-different p q h e) rewrite eq-tag | nil-tag =
    eq-different (run p) (run q) (λ eq → h (reflect eq)) (run e)

  call : ∀ {k f x y} → tree f ≡ f →
    Evalᵣ k Nil (CApp (CQuote f) (CQuote x)) y →
    Evalᵣ k Nil (CApp (CQuote f) (CQuote (tree x))) (tree y)
  call fixed p with run p
  ... | q rewrite app-tag | quote-tag | nil-tag | fixed = q

  same-verdict : ∀ {k checker bundle verdict} →
    tree checker ≡ checker → tree verdict ≡ verdict →
    Evalᵣ k Nil (CApp (CQuote checker) (CQuote bundle)) verdict →
    Evalᵣ k Nil (CApp (CQuote checker) (CQuote (tree bundle))) verdict
  same-verdict check-fixed result-fixed p with call check-fixed p
  ... | q rewrite result-fixed = q

  fixed-output : ∀ {k f x a} → tree f ≡ f → tree x ≡ x →
    Evalᵣ k Nil (CApp (CQuote f) (CQuote x)) (atom a) → ρ a ≡ a
  fixed-output f-fixed x-fixed p with call f-fixed p
  ... | q rewrite x-fixed = atom-eq (deterministic q p)
