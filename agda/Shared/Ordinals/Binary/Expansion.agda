{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Expansion where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Columns
open import Data.List.Base using (map; length)
open import Data.Nat.Properties using (<-trans; ≤-reflexive)
open import Shared.Ordinals.Binary.Profiles

private
  variable
    p q : Mat
    w : Col
    e r z : Profile
    d v a b c h n k i : ℕ
    ps qs l s : Stack
    row : Row

matrixBlock : Profile → ℕ → ℕ → Stack → Mat → Mat
matrixBlock r u v [] q = q
matrixBlock r u v (e ∷ ps) q =
  ifI (same (key r) (key e))
      (⟨ u + val D e , v + val M e , val T e ⟩ ∷ q)
      (⟨ ifI (occurs r (stored D e)) (u + val D e) (val D e) ,
         ifI (occurs r (stored M e)) (v + val M e) (val M e) , val T e ⟩ ∷ matrixBlock r u v ps q)

matrixCopies : Profile → ℕ → ℕ → Stack → ℕ → Mat → Mat
matrixCopies r d k ps zero p = p
matrixCopies r d k ps (suc n) p =
  matrixBlock r (offset (suc n) d) (offset (suc n) k) ps (matrixCopies r d k ps n p)

flags : ∀ p d c → Span r (profiles p) → val D r < d →
  let l = search D d (profiles p)
  in occurs r l ≡ I ×
     occurs r (search M c l) ≡ ifI (lt (val M r) c) (on (val D r) (val M r) (anc d p)) O
flags {r} p d c reach le =
  let g , t , _ = coherent p
      sp = subst (Span r) (sym (lookup g d)) (kept reach le)
      order = subst (Sorted (length p)) (sym (lookup g d)) (sorted D d (ordered p))
      eq = trans (project g d) (cong (anc d) (forget p))
      res = trans (cong (occurs r) (lookup (next-row t d) c)) (middle-path order sp c)
  in seen (member sp) , trans res (cong (λ l → ifI (lt (val M r) c) (on (val D r) (val M r) l) O) eq)

same-block : ∀ p u v q → Span r (profiles p) →
  matrixBlock r u v (profiles p) q ≡ copy (val D r) (val M r) u v p q
same-block (⟨ d , c , i ⟩ ∷ p) u v q at
  rewrite self (length p) | skip≥ {d = d} ≤-refl = refl
same-block (⟨ d , c , i ⟩ ∷ p) u v q (deeper le rest)
  rewrite distinct (below (ordered p) (member rest)) | less le
        | proj₁ (flags p d c rest le) | proj₂ (flags p d c rest le)
        | same-block p u v q rest = refl

last-copy : ∀ s n j p → repeat s (suc n) j p ≡ one s (suc (n + j)) (repeat s n j p)
last-copy s zero j p = refl
last-copy s (suc n) j p rewrite last-copy s n (suc j) (one s j p) | +-suc n j = refl

next-copy : ∀ s n → extra s (suc n) ≡ one s (suc n) (extra s n)
next-copy s zero = refl
next-copy s (suc n) rewrite last-copy s n 1 (old s) | +-suc n 0 | +-identityʳ n = refl

same-copies : ∀ p d k n → Span r (profiles p) →
  matrixCopies r d k (profiles p) n p ≡ extra (block (val D r) (val M r) d k p) n
same-copies p d k zero reach = refl
same-copies {r} p d k (suc n) reach
  rewrite next-copy (block (val D r) (val M r) d k p) n | same-copies p d k n reach =
  same-block p _ _ _ reach

highest : ℕ → ℕ → ℕ → Mat → Stack → Stack → Stack → Mat
highest n d c p l s (r ∷ _) =
  matrixCopies r (d ∸ val D r) (c ∸ val M r) (profiles p) n p
highest n d c p l (r ∷ _) [] =
  matrixCopies r (d ∸ val D r) 0 (profiles p) n p
highest n d c p (r ∷ _) [] [] = matrixCopies r 0 0 (profiles p) n p
highest n d c p [] [] [] = p

expand : ℕ → Col → Mat → Mat
expand n ⟨ d , c , a ⟩ p =
  let l = search D d (profiles p)
      s = search M c l
      t = search T a s
  in highest n d c p l s t

Inside : Stack → Stack → Set
Inside ps qs = ∀ {e} → In e ps → In e qs

choice : ∀ n d c p l s t → Inside t s → Inside s l → Inside l (scan D d (profiles p)) →
  highest n d c p l s t ≡ choose n d c p (map col l) (map col s) (head (map col t))
choice n d c p l s (r ∷ t) ts sl lp =
  same-copies p _ _ n (proj₂ (span d (profiles p) (lp (sl (ts first)))))
choice n d c p l (r ∷ s) [] ts sl lp =
  same-copies p _ _ n (proj₂ (span d (profiles p) (lp (sl first))))
choice n d c p (r ∷ l) [] [] ts sl lp =
  same-copies p 0 0 n (proj₂ (span d (profiles p) (lp first)))
choice n d c p [] [] [] _ _ _ = refl

first-path : ∀ d p → map col (search D d (profiles p)) ≡ anc d p
first-path d p = trans (project (proj₁ (coherent p)) d) (cong (anc d) (forget p))

second-path : ∀ c d p → map col (search M c (search D d (profiles p))) ≡ chain c (anc d p)
second-path c d p =
  trans (project (next-row (proj₁ (proj₂ (coherent p))) d) c) (cong (chain c) (first-path d p))

third-path : ∀ a c d p →
  head (map col (search T a (search M c (search D d (profiles p))))) ≡ higher a (chain c (anc d p))
third-path a c d p =
  let ok = next-row (upper (proj₂ (proj₂ (coherent p))) d) c
      cols = trans (project ok a) (cong (path top a) (second-path c d p))
  in trans (cong head cols) (top-path a (chain c (anc d p)))

agrees : ∀ n w p → expand n w p ≡ cut n w p
agrees n ⟨ d , c , a ⟩ p
  rewrite sym (third-path a c d p) | sym (second-path c d p) | sym (first-path d p) =
  let g , u , v = coherent p
      mid = next-row u d
      upper₁ = next-row (upper v d) c
  in choice n d c p _ _ _ (subset upper₁ a) (subset mid c) (λ q → subst (In _) (lookup g d) q)
