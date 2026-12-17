{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Blocks where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Columns

data Hole : Set where
  tip : Hole
  after : F → Hole → Hole
  inside : ℕ → Bit → Hole → Hole

private
  variable
    a b c d e h k l m n r u v : ℕ
    x y z : F
    p q w : Mat
    i j : Bit
    B : Hole
    s t : Signal

fill : Hole → F → F
fill tip y = y
fill (after x B) y = x ⊕ fill B y
fill (inside c i B) y = node c i (fill B y)

levels : Hole → ℕ
levels tip = 0
levels (after x B) = levels B
levels (inside c i B) = suc (levels B)

enclose : ∀ B → Move x y → Move (fill B x) (fill B y)
enclose tip m = m
enclose (after x B) m = last (enclose B m)
enclose (inside c i B) m = under 0 (enclose B m)

data Lane (b : ℕ) (t : Signal) : Hole → Signal → Set where
  end : Lane b t tip t
  beside : Lane b t B s → Lane b t (after x B) s
  through : ∀ {r} → b < c → Relay c i s r → Lane b t B s → Lane b t (inside c i B) r

along : Lane b t B s → Plug b i z x y t → Plug b i z (fill B x) (fill B y) s
along end m = m
along (beside l) m = right (along l m)
along (through p r l) m = down p r (along l m)

append-at : Lane b t B s → ∀ v x d p →
  draw (dye b v (fill B x)) d p ≡ draw (dye b v x) (levels B + d) (draw (dye b v (fill B ε)) d p)
append-at end v x d p = refl
append-at (beside {x = y} l) v x d p = append-at l v x d (draw (dye _ v y) d p)
append-at {b = b} (through {c = c} {i = i} {B = B} le r l) v x d p
  rewrite raised le v i (fill B x) | raised le v i (fill B ε)
        | append-at l v x (suc d) (⟨ d , v + c , num i ⟩ ∷ p) | +-suc (levels B) d = refl

data Kind (b : ℕ) : Bit → ℕ → Bit → ℕ → Signal → Set where
  second : b < m → Kind b i m j 0 low
  highest : b < m → m ≡ k + b → Kind b O m I k (high m)

supply : Kind b i m j k t → ∀ x →
  Plug b i x (node m j ε) (node (k + b) i (dye b k x)) t
supply {b = b} (second p) x rewrite zero-dye b x = put p
supply (highest p refl) x = lift refl p refl (dyed _ _ x)

tower : Hole → ℕ → Bit → ℕ → ℕ → F
tower B b i k zero = fill B ε
tower B b i k (suc n) = fill B (node (k + b) i (dye b k (tower B b i k n)))

graft : Kind b i m j k t → Lane b t B s → ∀ n →
  Move (node b i (fill B (node m j ε))) (node b i (tower B b i k n))
graft {B = B} _ _ zero = under 0 (enclose B erase)
graft a l (suc n) = next (graft a l n) (along l (supply a _))

zero-offset : ∀ n → offset n 0 ≡ 0
zero-offset zero = refl
zero-offset (suc n) = zero-offset n

raised-copy : Kind b i m j k t → ∀ n x →
  dye b (offset n k) (node (k + b) i (dye b k x)) ≡
  node (offset (suc n) k + b) i (dye b (offset (suc n) k) x)
raised-copy {b = b} {i = i} (second p) n x
  rewrite zero-offset n | zero-dye b (node b i (dye b 0 x)) = refl
raised-copy {b = b} {k = k} (highest p refl) n x
  rewrite raised p (offset n k) O (dye b k x) | combine b (offset n k) k x
        | sym (+-assoc (offset n k) k b) | +-comm (offset n k) k = refl

δ : Hole → ℕ
δ B = suc (levels B)

next-height : ∀ B n h →
  levels B + suc (offset n (δ B) + h) ≡ offset (suc n) (δ B) + h
next-height B n h rewrite +-suc (levels B) (offset n (δ B) + h)
  | +-assoc (levels B) (offset n (δ B)) h = refl

plan : Hole → ℕ → Bit → ℕ → ℕ → Mat → Block
plan B b i h k p = block h b (δ B) k (draw (node b i (fill B ε)) h p)

printed-tower : Kind b i m j k t → Lane b t B s → ∀ h p q n r →
  draw (node (offset r k + b) i (dye b (offset r k) (tower B b i k n))) (offset r (δ B) + h) q ≡
  repeat (plan B b i h k p) n r q
printed-tower {b} {i} {k = k} {B = B} a l h p q zero r =
  sym (whole (fill B ε) h b i p q (δ B) k r)
printed-tower {b} {i} {k = k} {B = B} a l h p q (suc n) r
  rewrite whole (fill B ε) h b i p q (δ B) k r
        | append-at l (offset r k) (node (k + b) i (dye b k (tower B b i k n)))
            (suc (offset r (δ B) + h)) (⟨ offset r (δ B) + h , offset r k + b , num i ⟩ ∷ q)
        | raised-copy a r (tower B b i k n)
        | next-height B r h = printed-tower a l h p _ n (suc r)

print-extra : Kind b i m j k t → Lane b t B s → ∀ h p n →
  draw (node b i (tower B b i k n)) h p ≡ extra (plan B b i h k p) n
print-extra a l h p zero = refl
print-extra {b} {i} {k = k} {B = B} a l h p (suc n)
  with printed-tower a l h p p (suc n) 0
... | eq rewrite whole (fill B ε) h b i p p (δ B) k 0
               | zero-dye b (tower B b i k (suc n)) | zero-dye b (fill B ε) = eq

siblings : ∀ x h p n → draw (copies (suc n) x) h p ≡ draw (copies n x) h (draw x h p)
siblings x h p zero = refl
siblings x h p (suc n) = cong (draw x h) (siblings x h p n)

steady : ∀ x h b i p q n →
  one (block h b 0 0 (draw (node b i x) h p)) n q ≡ draw (node b i x) h q
steady x h b i p q n rewrite whole x h b i p q 0 0 n | zero-offset n | zero-dye b x = refl

parallel-blocks : ∀ x h b i p q n r →
  draw (copies n (node b i x)) h q ≡ repeat (block h b 0 0 (draw (node b i x) h p)) n r q
parallel-blocks x h b i p q zero r = sym (steady x h b i p q r)
parallel-blocks x h b i p q (suc n) r
  rewrite steady x h b i p q r | siblings (node b i x) h q n =
  parallel-blocks x h b i p _ n (suc r)

print-parallel : ∀ x h b i p n →
  draw (copies n (node b i x)) h p ≡ extra (block h b 0 0 (draw (node b i x) h p)) n
print-parallel x h b i p zero = refl
print-parallel x h b i p (suc n) rewrite siblings (node b i x) h p n =
  parallel-blocks x h b i p _ n 1
