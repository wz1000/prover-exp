{-# OPTIONS --safe #-}

module Shared.Search.Support where

open import Data.List using (_∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import Shared.Evaluation.Evaluation using (Evalᵣ; var-here; var-there; quote′; pair; lam; app;
  let′; split-pair; split-atom; eq-same; eq-different)
open import Shared.Kernel.Syntax
open import Shared.Search.AtomSearch using (Stock; names)

Built : Stock → Tree → Set
Built xs (atom a) = a ∈ xs
Built xs (l ∙ r) = Built xs l × Built xs r

build : ∀ {xs} t → (∀ {a} → a ∈ names t → a ∈ xs) → Built xs t
build (atom a) inc = inc (here refl)
build (l ∙ r) inc =
  build l (λ p → inc (∈-++⁺ˡ p)) , build r (λ p → inc (∈-++⁺ʳ (names l) p))

contains : ∀ {a xs} t → Built xs t → a ∈ names t → a ∈ xs
contains (atom _) built (here refl) = built
contains (l ∙ r) (left , right) p with ∈-++⁻ (names l) p
... | inj₁ q = contains l left q
... | inj₂ q = contains r right q

module _ {xs : Stock} (closure : "Clo" ∈ xs) where
  support : ∀ {k r c v} → Evalᵣ k r c v → Built xs r → Built xs c → Built xs v
  support var-here (value , _) _ = value
  support (var-there d) (_ , r) (tag , (_ , n) , nil) = support d r (tag , n , nil)
  support quote′ r (_ , value , _) = value
  support (pair d e) r (_ , l , h , _) = support d r l , support e r h
  support (lam d) r (_ , env , body , nil) = closure , support d r env , body , nil
  support (app d e run) r (_ , f , a , _) with support d r f
  ... | _ , env , body , _ = support run (support e r a , env) body
  support (let′ d e) r (_ , a , b , _) = support e (support d r a , r) b
  support (split-pair d e) r (_ , s , a , _ , _) with support d r s
  ... | l , h = support e (l , h , r) a
  support (split-atom _ _ e) r (_ , _ , _ , b , _) = support e r b
  support (eq-same _ _ d) r (_ , _ , _ , t , _ , _) = support d r t
  support (eq-different _ _ _ d) r (_ , _ , _ , _ , e , _) = support d r e

call-support : ∀ {xs k f u v} → Evalᵣ k Nil (CApp (CQuote f) (CQuote u)) v →
  Built xs f → Built xs u → Built xs v
call-support (app quote′ quote′ run) (closure , env , body , _) input =
  support closure run (input , env) body
