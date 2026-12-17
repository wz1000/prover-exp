{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Profiles where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Columns
open import Data.List.Base using (map; length)
open import Data.Nat.Properties using (<-trans)

data Row : Set where D M T : Row

data Profile : Set where
  entry : ℕ → Col → List Profile → List Profile → List Profile → Profile

Stack = List Profile

key : Profile → ℕ
key (entry n _ _ _ _) = n

col : Profile → Col
col (entry _ w _ _ _) = w

stored : Row → Profile → Stack
stored D (entry _ _ l _ _) = l
stored M (entry _ _ _ s _) = s
stored T (entry _ _ _ _ t) = t

value : Row → Col → ℕ
value D = depth
value M = middle
value T = top

val : Row → Profile → ℕ
val j x = value j (col x)

private
  variable
    p q : Mat
    w : Col
    e r z : Profile
    d v a b c h n k i : ℕ
    ps qs l s : Stack
    row : Row

search : Row → ℕ → Stack → Stack
search j v [] = []
search j v (e ∷ ps) = ifI (lt (val j e) v) (e ∷ stored j e) (search j v ps)

scan : Row → ℕ → Stack → Stack
scan j v [] = []
scan j v (e ∷ ps) = ifI (lt (val j e) v) (e ∷ scan j (val j e) ps) (scan j v ps)

build : ℕ → Col → Stack → Profile
build n w ps =
  let l = search D (depth w) ps
      s = search M (middle w) l
  in entry n w l s (search T (top w) s)

profiles : Mat → Stack
profiles [] = []
profiles (w ∷ p) = build (length p) w (profiles p) ∷ profiles p

data Good (j : Row) : Stack → Set where
  nil : Good j []
  more : Good j ps → stored j e ≡ scan j (val j e) ps → Good j (e ∷ ps)

lookup : Good row ps → ∀ v → search row v ps ≡ scan row v ps
lookup nil _ = refl
lookup {row} (more {e = e} ok eq) v with lt (val row e) v
... | O = lookup ok v
... | I = cong (e ∷_) eq

mapped : ∀ row v ps → map col (scan row v ps) ≡ path (value row) v (map col ps)
mapped row v [] = refl
mapped row v (e ∷ ps) with lt (val row e) v
... | O = mapped row v ps
... | I = cong (col e ∷_) (mapped row (val row e) ps)

project : Good row ps → ∀ v → map col (search row v ps) ≡ path (value row) v (map col ps)
project {row} {ps} ok v = trans (cong (map col) (lookup ok v)) (mapped row v ps)

data Ready (j k : Row) : Stack → Set where
  nil : Ready j k []
  more : Ready j k ps → Good k (e ∷ stored j e) → Ready j k (e ∷ ps)

next-row : ∀ {j} → Ready row j ps → ∀ v → Good j (search row v ps)
next-row nil _ = nil
next-row {row} (more {e = e} ok yes₁) v with lt (val row e) v
... | O = next-row ok v
... | I = yes₁

data Depths : Stack → Set where
  nil : Depths []
  more : Depths ps → Ready M T (e ∷ stored D e) → Depths (e ∷ ps)

upper : Depths ps → ∀ d → Ready M T (search D d ps)
upper nil _ = nil
upper (more {e = e} ok p) d with lt (val D e) d
... | O = upper ok d
... | I = p

Coherent : Stack → Set
Coherent ps = Good D ps × Ready D M ps × Depths ps

coherent : ∀ p → Coherent (profiles p)
coherent [] = nil , nil , nil
coherent (w ∷ p) =
  let g , t , u = coherent p
      l = next-row t (depth w)
      r = upper u (depth w)
      q = next-row r (middle w)
  in more g (lookup g (depth w)) ,
     more t (more l (lookup l (middle w))) ,
     more u (more r (more q (lookup q (top w))))

forget : ∀ p → map col (profiles p) ≡ p
forget [] = refl
forget (w ∷ p) = cong (w ∷_) (forget p)

head : Mat → Maybe Col
head [] = nothing
head (w ∷ _) = just w

top-path : ∀ a p → head (path top a p) ≡ higher a p
top-path a [] with a
... | zero = refl
... | suc _ = refl
top-path zero (w ∷ p) = top-path zero p
top-path (suc a) (w ∷ p) with lt (top w) (suc a)
... | I = refl
... | O = top-path (suc a) p

data Sorted (n : ℕ) : Stack → Set where
  nil : Sorted n []
  cons : key e < n → Sorted (key e) ps → Sorted n (e ∷ ps)

ordered : ∀ p → Sorted (length p) (profiles p)
ordered [] = nil
ordered (w ∷ p) = cons ≤-refl (ordered p)

weaken : a ≤ b → Sorted a ps → Sorted b ps
weaken _ nil = nil
weaken p (cons q s₁) = cons (≤-trans q p) s₁

sorted : ∀ row v → Sorted n ps → Sorted n (scan row v ps)
sorted row v nil = nil
sorted row v (cons {e = e} lt₁ xs) with lt (val row e) v
... | O = weaken (<⇒≤ lt₁) (sorted row v xs)
... | I = cons lt₁ (sorted row (val row e) xs)

data In (r : Profile) : Stack → Set where
  first : In r (r ∷ ps)
  later : In r ps → In r (e ∷ ps)

below : Sorted n ps → In r ps → key r < n
below (cons p _) first = p
below (cons p q) (later u) = <-trans (below q u) p

included : ∀ j v ps → In r (scan j v ps) → In r ps
included j v [] ()
included j v (e ∷ ps) m with lt (val j e) v
... | O = later (included j v ps m)
... | I with m
...   | first = first
...   | later p = later (included j (val j e) ps p)

subset : Good row ps → ∀ v → In r (search row v ps) → In r ps
subset {row} {ps} ok v rewrite lookup ok v = included row v ps

data Span (r : Profile) : Stack → Set where
  at : Span r (r ∷ ps)
  deeper : val D r < val D e → Span r ps → Span r (e ∷ ps)

member : Span r ps → In r ps
member at = first
member (deeper _ p) = later (member p)

span : ∀ d ps → In r (scan D d ps) → val D r < d × Span r ps
span d [] ()
span d (e ∷ ps) m with suc (val D e) ≤? d
... | no q =
  let le , s₁ = span d ps m in le , deeper (≤-trans le (≤-pred (≰⇒> q))) s₁
... | yes p with m
...   | first = p , at
...   | later u =
  let le , s₁ = span (val D e) ps u in <-trans le p , deeper le s₁

kept : Span r ps → val D r < d → Span r (scan D d ps)
kept at lt₁ rewrite less lt₁ = at
kept {d = d} (deeper {e = e} lt₁ rest) lt₂ with lt (val D e) d
... | O = kept rest lt₂
... | I = deeper lt₁ (kept rest lt₁)

same : ℕ → ℕ → Bit
same x y = ifI (lt x y) O (ifI (lt y x) O I)

self : ∀ n → same n n ≡ I
self n rewrite skip≥ {d = n} ≤-refl = refl

distinct : a < b → same a b ≡ O
distinct p rewrite less p = refl

occurs : Profile → Stack → Bit
occurs r [] = O
occurs r (e ∷ ps) = ifI (same (key r) (key e)) I (occurs r ps)

seen : In r ps → occurs r ps ≡ I
seen {r} first rewrite self (key r) = refl
seen {r} (later {e = e} p) rewrite seen p with same (key r) (key e)
... | O = refl
... | I = refl

absent : Sorted n ps → n ≤ key r → occurs r ps ≡ O
absent nil _ = refl
absent {r = r} (cons {e = e} lt₁ xs) bound
  rewrite less (≤-trans lt₁ bound) | skip≥ (<⇒≤ (≤-trans lt₁ bound)) =
  absent xs (<⇒≤ (≤-trans lt₁ bound))

middle-path : Sorted n ps → Span r ps → ∀ c →
  occurs r (scan M c ps) ≡ ifI (lt (val M r) c) (on (val D r) (val M r) (map col ps)) O
middle-path {r = r} (cons _ q) at c
  rewrite skip≥ {d = val D r} ≤-refl with lt (val M r) c
... | I rewrite self (key r) = refl
... | O = absent (sorted M c q) ≤-refl
middle-path {r = r} (cons {e = e} _ q) (deeper le rest) c
  rewrite less le with suc (val M e) ≤? c
... | yes ec rewrite distinct (below q (member rest)) | middle-path q rest (val M e)
  with suc (val M r) ≤? val M e
...   | yes re rewrite less (<-trans re ec) = refl
...   | no re with lt (val M r) c
...     | O = refl
...     | I = refl
middle-path {r = r} (cons {e = e} _ q) (deeper le rest) c | no ec
  rewrite middle-path q rest c with suc (val M r) ≤? c
... | no rc = refl
... | yes rc rewrite less (≤-trans rc (≤-pred (≰⇒> ec))) = refl
