{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Search where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Columns
open import Shared.Ordinals.Binary.Blocks
open import Shared.Ordinals.Binary.Support using (Classical)
open import Shared.Ordinals.Binary.Simulation using (graft-induction)

private
  variable
    a b c d e h k l m n r u v : ℕ
    x y z : F
    p q w : Mat
    i j : Bit
    B : Hole
    s t : Signal
    o : Col

data Scan (h b : ℕ) : Bit → Signal → Mat → Set where
  found : Scan h b (bit a) s (⟨ h , b , a ⟩ ∷ p)
  past : b < c → Relay c (bit a) s t → Scan h b i t p → Scan h b i s (⟨ d , c , a ⟩ ∷ p)

low-search : ∀ m p → chain m p ≡ ⟨ h , b , a ⟩ ∷ q → b < m × Scan h b (bit a) low p
low-search m [] ()
low-search m (⟨ d , c , j ⟩ ∷ p) eq with suc c ≤? m
... | yes le with eq
...   | refl = le , found
low-search m (⟨ d , c , j ⟩ ∷ p) eq | no ge =
  let lt₁ , scan = low-search m p eq
  in lt₁ , past (≤-trans lt₁ (≤-pred (≰⇒> ge))) plain scan

bypass-zero : ∀ i → r ≤ c → Relay c i (high r) (high r)
bypass-zero O p = bypass p
bypass-zero I _ = pass

high-search : ∀ m p → higher 1 (chain m p) ≡ just ⟨ h , b , a ⟩ →
              b < m × a ≡ 0 × Scan h b (bit a) (high m) p
high-search m [] ()
high-search m (⟨ d , c , j ⟩ ∷ p) eq with suc c ≤? m
... | no ge =
  let lt₁ , eq₁ , scan = high-search m p eq
      le = ≤-pred (≰⇒> ge)
  in lt₁ , eq₁ , past (≤-trans lt₁ le) (bypass-zero (bit j) le) scan
... | yes lt₁ with j
...   | suc _ =
  let lt₂ , eq₁ , scan = high-search c p eq
  in ≤-trans lt₂ (<⇒≤ lt₁) , eq₁ , past lt₂ renew scan
...   | 0 with eq
...     | refl = lt₁ , refl , found

print : F → Mat
print x = draw x 0 []

Reaches : F → Mat → Set
Reaches x q = ∃ λ y → Move x y × print y ≡ q

data Focus (x : F) : ℕ → Mat → F → Set where
  start : Focus x 0 [] x
  sibling : Focus x d p (y ⊕ z) → Focus x d (draw y d p) z
  child : Focus x d p (node c i y) → Focus x (suc d) (⟨ d , c , num i ⟩ ∷ p) y

current : Focus x d p y → print x ≡ draw y d p
current start = refl
current (sibling q) = current q
current (child q) = current q

perform : Focus x d p y → Move y z → draw z d p ≡ q → Reaches x q
perform start m eq = _ , m , eq
perform (sibling f) m eq = perform f (last m) eq
perform (child f) m eq = perform f (under 0 m) eq

data View (x : F) : Set where
  silent : Reaches x (print x) → View x
  leaf : Focus x d p (node m i ε) → View x

locate : ∀ y → Focus x d p y → y ≡ ε ⊎ View x
locate ε _ = inj₁ refl
locate (stone _) f = inj₂ (silent (perform f fade (sym (current f))))
locate (y ⊕ z) f with locate z (sibling f)
... | inj₁ refl = inj₂ (silent (perform f drop (sym (current f))))
... | inj₂ v = inj₂ v
locate (node c i y) f with locate y (child f)
... | inj₁ refl = inj₂ (leaf f)
... | inj₂ v = inj₂ v

selected : Focus x d p y → y ≡ fill B (node m j ε) → Kind b i m j k t →
           Lane b t B s → Scan h b i s (anc d p) → ∀ n →
           Reaches x (extra (block h b ((levels B + d) ∸ h) k (draw (fill B ε) d p)) n)
selected start _ _ _ () n
selected {B = B} (sibling {d = d} {p = p} {y = y} f) refl a l scan n
  rewrite outside-path y d p ≤-refl =
  selected {B = after y B} f refl a (beside l) scan n
selected {B = B} (child {d = d} {p = p} {c = c} {i = i} f) refl a l scan n
  rewrite descend d c i p | +-suc (levels B) d with scan
... | found rewrite m+n∸n≡m (δ B) d | bit-num i = perform f (graft a l n) (print-extra a l d p n)
... | past lt₁ r u rewrite bit-num i = selected {B = inside c i B} f refl a (through lt₁ r l) u n

immediate : Focus x d p y → y ≡ fill B (node m j ε) → anc d p ≡ ⟨ h , b , a ⟩ ∷ q → ∀ n →
            Reaches x (extra (block h b 0 0 (draw (fill B ε) d p)) n)
immediate start _ () n
immediate {B = B} (sibling {d = d} {p = p} {y = y} f) refl eq n
  rewrite outside-path y d p ≤-refl =
  immediate {B = after y B} f refl eq n
immediate {B = B} (child {d = d} {p = p} {c = c} {i = i} f) refl eq n
  rewrite descend d c i p with eq
... | refl = perform f (under n (enclose B erase)) (print-parallel (fill B ε) d c i p n)

lower : Focus x d p (node m i ε) → ∀ n →
        Reaches x (middle-cut n d p (anc d p) (chain m (anc d p)))
lower {d = d} {p = p} {m = m} f n with chain m (anc d p) in eq
... | ⟨ h , b , j ⟩ ∷ q =
  let lt₁ , scan = low-search m (anc d p) eq
  in selected {B = tip} f refl (second lt₁) end scan n
... | [] with anc d p in parent
...   | [] = perform f erase refl
...   | ⟨ h , b , j ⟩ ∷ q = immediate {B = tip} f refl parent n

cut-leaf : Focus x d p (node m i ε) → ∀ n → Reaches x (cut n ⟨ d , m , num i ⟩ p)
cut-leaf {i = O} f n = lower f n
cut-leaf {d = d} {p = p} {m = m} {i = I} f n with higher 1 (chain m (anc d p)) in eq
... | nothing = lower f n
... | just ⟨ h , b , j ⟩ with high-search m (anc d p) eq
...   | lt₁ , refl , scan =
  selected {B = tip} f refl
    (highest lt₁ (sym (trans (+-comm (m ∸ b) b) (m+[n∸m]≡n (<⇒≤ lt₁))))) end scan n

data Edge : Mat → Mat → Set where
  take : ∀ n → Edge (cut n o p) (o ∷ p)

children : Focus x d p (node m i ε) → Edge q (print x) → Reaches x q
children f e with subst (Edge _) (current f) e
... | take n = cut-leaf f n

descends : ∀ x → (∀ {y} → Move x y → Acc Edge (print y)) → Acc Edge (print x)
descends x ih with locate x start
... | inj₁ refl = acc λ ()
... | inj₂ (silent (_ , m , eq)) = subst (Acc Edge) eq (ih m)
... | inj₂ (leaf f) = acc λ e →
  let _ , m , eq = children f e in subst (Acc Edge) eq (ih m)

binary-induction : Classical → ∀ x → Acc Edge (print x)
binary-induction em = graft-induction em (λ x → Acc Edge (print x)) descends
