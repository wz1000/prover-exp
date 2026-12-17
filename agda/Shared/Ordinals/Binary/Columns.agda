{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Columns where

open import Shared.Ordinals.Binary.Forest
open import Data.Nat using (_∸_) public
open import Data.Nat.Properties using
  (m≤n+m; +-monoʳ-<; +-identityʳ; +-comm; +-suc; m+n∸n≡m; m+[n∸m]≡n) public
open import Data.Maybe.Base using (Maybe; just; nothing) public
open import Relation.Binary.PropositionalEquality using (cong₂) public

record Col : Set where
  constructor ⟨_,_,_⟩
  field depth middle top : ℕ

open Col public
Mat = List Col

private
  variable
    a b c d e h k l m n r u v : ℕ
    x y z : F
    p q w : Mat
    i j : Bit

num : Bit → ℕ
num O = 0
num I = 1

bit : ℕ → Bit
bit 0 = O
bit (suc _) = I

bit-num : ∀ i → bit (num i) ≡ i
bit-num O = refl
bit-num I = refl

draw : F → ℕ → Mat → Mat
draw ε d p = p
draw (x ⊕ y) d p = draw y d (draw x d p)
draw (node c i x) d p = draw x (suc d) (⟨ d , c , num i ⟩ ∷ p)
draw (stone _) d p = p

lt : ℕ → ℕ → Bit
lt c d with suc c ≤? d
... | yes _ = I
... | no _ = O

less : c < d → lt c d ≡ I
less {c} {d} p with suc c ≤? d
... | yes _ = refl
... | no q = ⊥-elim (q p)

skip≥ : d ≤ c → lt c d ≡ O
skip≥ {d} {c} p with suc c ≤? d
... | yes q = ⊥-elim (≤⇒≯ p q)
... | no _ = refl

ifI : ∀ {A : Set} → Bit → A → A → A
ifI O x y = y
ifI I x y = x

path : (Col → ℕ) → ℕ → Mat → Mat
path row v [] = []
path row v (c ∷ p) = ifI (lt (row c) v) (c ∷ path row (row c) p) (path row v p)

anc = path depth
chain = path middle

higher : ℕ → Mat → Maybe Col
higher 0 _ = nothing
higher (suc a) [] = nothing
higher (suc a) (c ∷ p) = ifI (lt (top c) (suc a)) (just c) (higher (suc a) p)

on : ℕ → ℕ → Mat → Bit
on h b [] = I
on h b (⟨ d , c , _ ⟩ ∷ p) = ifI (lt h d) (ifI (lt b c) (on h b p) O) I

copy : ℕ → ℕ → ℕ → ℕ → Mat → Mat → Mat
copy h b u v [] q = q
copy h b u v (⟨ d , c , i ⟩ ∷ p) q =
  ifI (lt h d)
    (⟨ u + d , ifI (ifI (lt b c) (on h b (anc d p)) O) (v + c) c , i ⟩ ∷ copy h b u v p q)
    (⟨ u + d , v + c , i ⟩ ∷ q)

record Block : Set where
  constructor block
  field height label gap rise : ℕ
        old : Mat

open Block public

offset : ℕ → ℕ → ℕ
offset zero _ = 0
offset (suc n) d = d + offset n d

one : Block → ℕ → Mat → Mat
one (block h b d k p) n = copy h b (offset n d) (offset n k) p

repeat : Block → ℕ → ℕ → Mat → Mat
repeat s zero j p = one s j p
repeat s (suc n) j p = repeat s n (suc j) (one s j p)

extra : Block → ℕ → Mat
extra s zero = old s
extra s (suc n) = repeat s n 1 (old s)

depth-cut : ℕ → Mat → Mat → Mat
depth-cut n p [] = p
depth-cut n p (⟨ h , b , _ ⟩ ∷ _) = extra (block h b 0 0 p) n

middle-cut : ℕ → ℕ → Mat → Mat → Mat → Mat
middle-cut n d p l [] = depth-cut n p l
middle-cut n d p l (⟨ h , b , _ ⟩ ∷ _) = extra (block h b (d ∸ h) 0 p) n

choose : ℕ → ℕ → ℕ → Mat → Mat → Mat → Maybe Col → Mat
choose n d c p l s nothing = middle-cut n d p l s
choose n d c p l s (just ⟨ h , b , _ ⟩) = extra (block h b (d ∸ h) (c ∸ b) p) n

cut : ℕ → Col → Mat → Mat
cut n ⟨ d , c , i ⟩ p =
  let l = anc d p
      s = chain c l
  in choose n d c p l s (higher i s)

outside-path : ∀ x d p → e ≤ d → anc e (draw x d p) ≡ anc e p
outside-path ε _ _ _ = refl
outside-path (x ⊕ y) d p le = trans (outside-path y d (draw x d p) le) (outside-path x d p le)
outside-path (node c i x) d p le
  rewrite outside-path x (suc d) (⟨ d , c , num i ⟩ ∷ p) (m≤n⇒m≤1+n le) | skip≥ le = refl
outside-path (stone _) _ _ _ = refl

descend : ∀ d c i p → anc (suc d) (⟨ d , c , num i ⟩ ∷ p) ≡ ⟨ d , c , num i ⟩ ∷ anc d p
descend d c i p rewrite less {c = d} ≤-refl = refl

dye : ℕ → ℕ → F → F
dye b v x = proj₁ (paint b v x)

dyed : ∀ b v x → Paint b v x (dye b v x)
dyed b v x = proj₂ (paint b v x)

fixed : c ≤ b → ∀ v i x → dye b v (node c i x) ≡ node c i x
fixed {c} {b} p v i x with c ≤? b
... | yes _ = refl
... | no q = ⊥-elim (q p)

raised : b < c → ∀ v i x → dye b v (node c i x) ≡ node (v + c) i (dye b v x)
raised {b} {c} p v i x with c ≤? b
... | yes q = ⊥-elim (≤⇒≯ q p)
... | no _ = refl

zero-dye : ∀ b x → dye b 0 x ≡ x
zero-dye b ε = refl
zero-dye b (stone _) = refl
zero-dye b (x ⊕ y) = cong₂ _⊕_ (zero-dye b x) (zero-dye b y)
zero-dye b (node c i x) with c ≤? b
... | yes _ = refl
... | no _ = cong (node c i) (zero-dye b x)

combine : ∀ b v k x → dye b v (dye b k x) ≡ dye b (v + k) x
combine b v k ε = refl
combine b v k (stone _) = refl
combine b v k (x ⊕ y) = cong₂ _⊕_ (combine b v k x) (combine b v k y)
combine b v k (node c i x) with c ≤? b
... | yes p rewrite fixed p v i x = refl
... | no p rewrite raised (≤-trans (≰⇒> p) (m≤n+m c k)) v i (dye b k x)
                  | combine b v k x | +-assoc v k c = refl

tint : Bit → ℕ → ℕ → F → F
tint O b v x = x
tint I b v x = dye b v x

entries : ∀ i b v x y → tint i b v (x ⊕ y) ≡ tint i b v x ⊕ tint i b v y
entries O _ _ _ _ = refl
entries I _ _ _ _ = refl

tint-node : ∀ j b v c i x →
  let here = ifI (lt b c) j O
  in tint j b v (node c i x) ≡ node (ifI here (v + c) c) i (tint here b v x)
tint-node j b v c i x with c ≤? b
... | yes p rewrite skip≥ p with j
...   | O = refl
...   | I = fixed p v i x
tint-node j b v c i x | no p rewrite less (≰⇒> p) with j
...   | O = refl
...   | I = raised (≰⇒> p) v i x

copy-forest : ∀ x d p q h b u v → h < d →
  copy h b u v (draw x d p) q ≡ draw (tint (on h b (anc d p)) b v x) (u + d) (copy h b u v p q)
copy-forest ε d p q h b u v _ with on h b (anc d p)
... | O = refl
... | I = refl
copy-forest (stone _) d p q h b u v _ with on h b (anc d p)
... | O = refl
... | I = refl
copy-forest (x ⊕ y) d p q h b u v le
  rewrite entries (on h b (anc d p)) b v x y
        | copy-forest y d (draw x d p) q h b u v le
        | outside-path x d p ≤-refl
        | copy-forest x d p q h b u v le = refl
copy-forest (node c i x) d p q h b u v le
  rewrite copy-forest x (suc d) (⟨ d , c , num i ⟩ ∷ p) q h b u v (m≤n⇒m≤1+n le)
        | tint-node (on h b (anc d p)) b v c i x
        | descend d c i p | less le | +-suc u d = refl

whole-block : ∀ x h b i p q u v →
  copy h b u v (draw (node b i x) h p) q ≡ draw (node (v + b) i (dye b v x)) (u + h) q
whole-block x h b i p q u v
  rewrite copy-forest x (suc h) (⟨ h , b , num i ⟩ ∷ p) q h b u v ≤-refl
        | descend h b i p | skip≥ {d = h} ≤-refl | +-suc u h = refl

whole : ∀ x h b i p q d k n →
  one (block h b d k (draw (node b i x) h p)) n q ≡
  draw (node (offset n k + b) i (dye b (offset n k) x)) (offset n d + h) q
whole x h b i p q d k n = whole-block x h b i p q _ _
