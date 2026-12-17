{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Diagonal where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Columns
open import Shared.Ordinals.Binary.Search
open import Shared.Ordinals.Binary.Support using (Classical)

E₁ : Mat
E₁ = ⟨ 1 , 1 , 1 ⟩ ∷ ⟨ 0 , 0 , 0 ⟩ ∷ []

E₂ : Mat
E₂ = ⟨ 2 , 2 , 2 ⟩ ∷ E₁

ones : ℕ → Mat
ones zero = E₁
ones (suc n) = ⟨ suc (suc n) , suc (suc n) , 1 ⟩ ∷ ones n

unit : ∀ n → offset n 1 ≡ n
unit zero = refl
unit (suc n) = cong suc (unit n)

one-block : ∀ n → one (block 1 1 1 1 E₁) (suc n) (ones n) ≡ ones (suc n)
one-block n rewrite unit n | +-suc n 0 | +-identityʳ n = refl

more : ∀ k n → repeat (block 1 1 1 1 E₁) k (suc n) (ones n) ≡ ones (suc (k + n))
more zero n = one-block n
more (suc k) n rewrite one-block n =
  trans (more k (suc n)) (cong (λ j → ones (suc j)) (+-suc k n))

first-cut : ∀ n → cut n ⟨ 2 , 2 , 2 ⟩ E₁ ≡ ones n
first-cut zero = refl
first-cut (suc n) = trans (more n 0) (cong (λ k → ones (suc k)) (+-identityʳ n))

spine : ∀ n → ∃ λ (C : F → F) → ∀ x → print (C x) ≡ draw x (suc (suc n)) (ones n)
spine zero = (λ x → node 0 O (node 1 I x)) , λ x → refl
spine (suc n) =
  let C , run = spine n
      add = node (suc (suc n)) I
  in (λ x → C (add x)) , λ x → run (add x)

chains : Classical → ∀ n → Acc Edge (ones n)
chains em n = let C , run = spine n in subst (Acc Edge) (run ε) (binary-induction em (C ε))

second-diagonal : Classical → Acc Edge E₂
second-diagonal em = acc λ where
  (take n) → subst (Acc Edge) (sym (first-cut n)) (chains em n)
