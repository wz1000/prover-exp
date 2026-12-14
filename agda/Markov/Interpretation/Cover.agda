{-# OPTIONS --safe #-}

module Markov.Interpretation.Cover (Answer : Set) where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _,_)
open import Data.Unit using (⊤; tt)

open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Shared.Kernel.Syntax as Syntax using (Tree; numeral; Nil)

Hit : Tree → Tree → Set
Hit c v = Σ[ n ∈ ℕ ] Evalᵣ (numeral n) Nil c v

mutual
  data Plan : Set where
    done : Plan
    stop : Answer → Plan
    ask : ∀ c v → ((Hit c v → Answer) → Answer) → Plan
    then′ : (p : Plan) → (Path p → Plan) → Plan

  Path : Plan → Set
  Path done = ⊤
  Path (stop _) = ⊥
  Path (ask c v _) = Hit c v
  Path (then′ p f) = Σ[ i ∈ Path p ] Path (f i)

dense : ∀ p → (Path p → Answer) → Answer
dense done k = k tt
dense (stop a) k = a
dense (ask c v h) = h
dense (then′ p f) k = dense p λ i → dense (f i) λ j → k (i , j)

record J (A : Set) : Set where
  constructor cover
  field
    plan : Plan
    out : Path plan → A

open J public

private
  variable
    A B : Set

pure : A → J A
pure a = cover done λ _ → a

mapJ : (A → B) → J A → J B
mapJ f a = cover (plan a) λ i → f (out a i)

infixl 1 _>>=_
_>>=_ : J A → (A → J B) → J B
a >>= f = cover (then′ (plan a) (λ i → plan (f (out a i)))) λ { (i , j) → out (f (out a i)) j }

choose : ∀ p → J (Path p)
choose p = cover p λ i → i

run : J A → (A → Answer) → Answer
run a k = dense (plan a) λ i → k (out a i)

abort : Answer → J ⊥
abort a = choose (stop a)

search : ∀ c v → ((Hit c v → Answer) → Answer) → J (Hit c v)
search c v h = choose (ask c v h)
