{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Matrix where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Columns
open import Shared.Ordinals.Binary.Profiles
open import Shared.Ordinals.Binary.Expansion
open import Shared.Ordinals.Binary.Blocks using (zero-offset)
open import Shared.Ordinals.Binary.Search using (Edge; print; binary-induction; take)
open import Shared.Ordinals.Binary.Diagonal using (second-diagonal)
open import Shared.Ordinals.Binary.Support using (Classical)
open import Data.Nat using (_⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ⊔-lub)
open import Data.List.Base using (map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)

data Cell : Set where
  blank : Cell
  one-row : ℕ → Cell
  two-rows : ℕ → ℕ → Cell
  three-rows : ℕ → ℕ → ℕ → Cell

Matrix = List Cell

private
  variable
    d c a b k h n u v : ℕ
    p q : Mat
    x : Cell
    w : Col
    xs ys : Matrix

pad : Cell → Col
pad blank = ⟨ 0 , 0 , 0 ⟩
pad (one-row d) = ⟨ d , 0 , 0 ⟩
pad (two-rows d c) = ⟨ d , c , 0 ⟩
pad (three-rows d c a) = ⟨ d , c , a ⟩

keep : ℕ → Col → Cell
keep 0 _ = blank
keep 1 w = one-row (depth w)
keep 2 w = two-rows (depth w) (middle w)
keep (suc (suc (suc _))) w = three-rows (depth w) (middle w) (top w)

extent : Col → ℕ
extent ⟨ _ , _ , suc a ⟩ = 3
extent ⟨ _ , suc c , 0 ⟩ = 2
extent ⟨ suc d , 0 , 0 ⟩ = 1
extent ⟨ 0 , 0 , 0 ⟩ = 0

rows : Mat → ℕ
rows [] = 0
rows (w ∷ p) = extent w ⊔ rows p

trim : Mat → Matrix
trim p = map (keep (rows p)) p

fits : ∀ h w → extent w ≤ h → pad (keep h w) ≡ w
fits 0 ⟨ 0 , 0 , 0 ⟩ _ = refl
fits 0 ⟨ suc _ , 0 , 0 ⟩ ()
fits 1 ⟨ _ , 0 , 0 ⟩ _ = refl
fits 0 ⟨ _ , suc _ , 0 ⟩ ()
fits 1 ⟨ _ , suc _ , 0 ⟩ (s≤s ())
fits 2 ⟨ _ , _ , 0 ⟩ _ = refl
fits 0 ⟨ _ , _ , suc _ ⟩ ()
fits 1 ⟨ _ , _ , suc _ ⟩ (s≤s ())
fits 2 ⟨ _ , _ , suc _ ⟩ (s≤s (s≤s ()))
fits (suc (suc (suc _))) _ _ = refl

restore : ∀ p h → rows p ≤ h → map pad (map (keep h) p) ≡ p
restore [] _ _ = refl
restore (w ∷ p) h le =
  cong₂ _∷_ (fits h w (≤-trans (m≤m⊔n _ _) le)) (restore p h (≤-trans (m≤n⊔m _ _) le))

padded : ∀ p → map pad (trim p) ≡ p
padded p = restore p _ ≤-refl

raw : ℕ → Cell → Mat → Mat
raw n blank p = p
raw n (one-row d) p = highest n d 0 p (search D d (profiles p)) [] []
raw n (two-rows d c) p =
  let l = search D d (profiles p) in highest n d c p l (search M c l) []
raw n (three-rows d c a) p = expand n ⟨ d , c , a ⟩ p

no-parent : ∀ j ps → search j 0 ps ≡ []
no-parent j [] = refl
no-parent j (e ∷ ps) = no-parent j ps

raw-padded : ∀ n x p → raw n x p ≡ expand n (pad x) p
raw-padded n blank p rewrite no-parent D (profiles p) = refl
raw-padded n (one-row d) p rewrite no-parent M (search D d (profiles p)) = refl
raw-padded n (two-rows d c) p rewrite no-parent T (search M c (search D d (profiles p))) = refl
raw-padded n (three-rows _ _ _) p = refl

matrixStep : ℕ → Cell → Matrix → Matrix
matrixStep n x xs = trim (raw n x (map pad xs))

data Branch : Matrix → Matrix → Set where
  step : ∀ n → Branch (matrixStep n x xs) (x ∷ xs)

pad-edge : Branch ys xs → Edge (map pad ys) (map pad xs)
pad-edge (step {x = x} {xs = xs} n)
  rewrite padded (raw n x (map pad xs))
        | raw-padded n x (map pad xs)
        | agrees n (pad x) (map pad xs) = take n

shorten : Acc Edge (map pad xs) → Acc Branch xs
shorten (acc rec) = acc (λ m → shorten (rec (pad-edge m)))

diagonal : Matrix
diagonal = three-rows 2 2 2 ∷ three-rows 1 1 1 ∷ three-rows 0 0 0 ∷ []

accessible : Classical → Acc Branch diagonal
accessible em = shorten (second-diagonal em)

binary : Classical → ∀ f → Acc Branch (trim (print f))
binary em f = shorten (subst (Acc Edge) (sym (padded (print f))) (binary-induction em f))

Fits : ℕ → Mat → Set
Fits h = All (λ w → extent w ≤ h)

bounded : ∀ p → rows p ≤ h → Fits h p
bounded [] _ = []
bounded (w ∷ p) le = ≤-trans (m≤m⊔n _ _) le ∷ bounded p (≤-trans (m≤n⊔m _ _) le)

height-limit : Fits h p → rows p ≤ h
height-limit [] = z≤n
height-limit (l ∷ ls) = ⊔-lub l (height-limit ls)

Allowed : ℕ → ℕ → ℕ → Set
Allowed h u v = (h < 2 → u ≡ 0) × (h < 3 → v ≡ 0)

room : ∀ d c → extent ⟨ d , c , 0 ⟩ ≤ 2
room zero zero = z≤n
room (suc _) zero = s≤s z≤n
room _ (suc _) = ≤-refl

tall : ∀ {n} w → extent w ≤ suc (suc (suc n))
tall ⟨ 0 , 0 , 0 ⟩ = z≤n
tall ⟨ suc _ , 0 , 0 ⟩ = s≤s z≤n
tall ⟨ _ , suc _ , 0 ⟩ = s≤s (s≤s z≤n)
tall ⟨ _ , _ , suc _ ⟩ = s≤s (s≤s (s≤s z≤n))

unchanged : Allowed h u v → extent ⟨ d , c , a ⟩ ≤ h → ∀ i →
  extent ⟨ u + d , ifI i (v + c) c , a ⟩ ≤ h
unchanged {h = 0} (du , dv) p i rewrite du (s≤s z≤n) | dv (s≤s z≤n) with i
... | O = p
... | I = p
unchanged {h = 1} (du , dv) p i rewrite du ≤-refl | dv (s≤s (s≤s z≤n)) with i
... | O = p
... | I = p
unchanged {h = 2} {a = 0} (_ , dv) p i rewrite dv ≤-refl with i
... | O = room _ _
... | I = room _ _
unchanged {h = 2} {a = suc a} _ (s≤s (s≤s ())) _
unchanged {h = suc (suc (suc _))} _ _ _ = tall _

copy-limit : ∀ b k p → Allowed h u v → Fits h p → Fits h q → Fits h (copy b k u v p q)
copy-limit b k [] _ _ acc₁ = acc₁
copy-limit b k (⟨ d , c , a ⟩ ∷ p) allowed (l ∷ ls) acc₁ with lt b d
... | O = unchanged allowed l I ∷ acc₁
... | I = unchanged allowed l (ifI (lt k c) (on b k (anc d p)) O) ∷ copy-limit b k p allowed ls acc₁

repeat-limit : ∀ b c n → Allowed h d k → Fits h p → Fits h (extra (block b c d k p) n)
repeat-limit b c zero _ old₁ = old₁
repeat-limit {h} {d} {k} {p} b c (suc n) ok old₁
  rewrite next-copy (block b c d k p) n =
  copy-limit b c p (off d (proj₁ ok) , off k (proj₂ ok)) old₁ (repeat-limit b c n ok old₁)
  where
  off : ∀ {v} d → (h < v → d ≡ 0) → h < v → offset (suc n) d ≡ 0
  off d g le rewrite g le = zero-offset (suc n)

depth-limit : ∀ l n → Fits h p → Fits h (depth-cut n p l)
depth-limit [] _ ok = ok
depth-limit (_ ∷ _) n ok = repeat-limit _ _ n ((λ _ → refl) , (λ _ → refl)) ok

middle-limit : ∀ l s n d → 2 ≤ h → Fits h p → Fits h (middle-cut n d p l s)
middle-limit l [] n d _ ok = depth-limit l n ok
middle-limit l (_ ∷ _) n d le ok = repeat-limit _ _ n ((λ p → ⊥-elim (≤⇒≯ le p)) , (λ _ → refl)) ok

top-limit : ∀ l s t n d c → 3 ≤ h → Fits h p → Fits h (choose n d c p l s t)
top-limit l s nothing n d c le ok = middle-limit l s n d (≤-trans (s≤s (s≤s z≤n)) le) ok
top-limit l s (just _) n d c le ok = repeat-limit _ _ n
  ((λ p → ⊥-elim (≤⇒≯ (≤-trans (s≤s (s≤s z≤n)) le) p)) , (λ p → ⊥-elim (≤⇒≯ le p))) ok

no-middle : ∀ l → chain 0 l ≡ []
no-middle [] = refl
no-middle (_ ∷ l) = no-middle l

no-new-rows : ∀ n w p → rows (cut n w p) ≤ rows (w ∷ p)
no-new-rows n ⟨ d , 0 , 0 ⟩ p rewrite no-middle (anc d p) =
  height-limit (depth-limit (anc d p) n (bounded p (m≤n⊔m _ _)))
no-new-rows n ⟨ d , suc c , 0 ⟩ p =
  let l = anc d p
  in height-limit (middle-limit l (chain (suc c) l) n d (m≤m⊔n 2 (rows p)) (bounded p (m≤n⊔m 2 (rows p))))
no-new-rows n ⟨ d , c , suc a ⟩ p =
  let l = anc d p
      s = chain c l
  in height-limit (top-limit l s (higher (suc a) s) n d c (m≤m⊔n 3 (rows p)) (bounded p (m≤n⊔m 3 (rows p))))

height-decreases-weakly : Branch ys xs → rows (map pad ys) ≤ rows (map pad xs)
height-decreases-weakly (step {x = x} {xs} n)
  rewrite padded (raw n x (map pad xs)) | raw-padded n x (map pad xs)
        | agrees n (pad x) (map pad xs) =
  no-new-rows n (pad x) (map pad xs)
