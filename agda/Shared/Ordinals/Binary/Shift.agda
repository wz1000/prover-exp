{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Shift where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Support
open import Data.Nat.Properties using (+-monoʳ-<; +-cancelˡ-<; +-comm; m≤n+m; +-cancelˡ-≡)

private
  variable
    a b c d m n r k l : ℕ
    x y z h g u v w : F
    i j : Bit
    α : Rank
    f : Trace
    s t : Signal

data Hot (b c : ℕ) : Bit → Set where
  base : b ≤ c → Hot b c O
  above : b < c → Hot b c I

weak : Hot b c i → b ≤ c
weak (base p) = p
weak (above p) = <⇒≤ p

bright : Hot b c I → b < c
bright (above p) = p

Small : ℕ → F → Set
Small m y = ∃ λ r → r < m × Outer r y

data Shift (f : Trace) (b k : ℕ) : F → F → Set where
  cold : Outer b x → Shift f b k x x
  fork : Shift f b k x y → Shift f b k u v → Shift f b k (x ⊕ u) (y ⊕ v)
  hot : Hot b c i → Shift f b k x y → Shift f b k (node c i x) (node (k + c) i y)
  sealed : Small (k + b) y → Budget f (k + b) y α → Shift f b k (stone α) y

start : ∀ {f b k x y} → Paint b k x y → Shift f b k x y
start nil = cold nil
start inert = cold inert
start (pair p q) = fork (start p) (start q)
start (skip p) = cold (root p)
start (raise {i = O} p q) = hot (base (<⇒≤ p)) (start q)
start (raise {i = I} p q) = hot (above p) (start q)

parallel : ∀ n → Shift f b k x y → Shift f b k (copies n x) (copies n y)
parallel zero p = p
parallel (suc n) p = fork (parallel n p) p

swap : ∀ l k c → l + (k + c) ≡ k + (l + c)
swap l k c = trans (sym (+-assoc l k c))
  (trans (cong (_+ c) (+-comm l k)) (+-assoc k l c))

exchange : b ≤ a → Shift f b k x y → Paint (k + a) l y z →
           ∃ λ u → Paint a l x u × Shift f b k u z
exchange {a = a} {k = k} ba (cold p) q rewrite sym (paint-below p (≤-trans ba (m≤n+m a k)) q) =
  let u , t = paint _ _ _ in _ , t , subst (λ v → Shift _ _ _ v _) (paint-below p ba t) (cold p)
exchange ba (sealed (r , lt , p) s) q
  rewrite sym (paint-below p (≤-trans (<⇒≤ lt) (+-monoʳ-≤ _ ba)) q) =
  _ , inert , sealed (r , lt , p) s
exchange ba (fork x y) (pair u v) =
  let _ , p , q = exchange ba x u
      _ , h , g = exchange ba y v
  in _ , pair p h , fork q g
exchange ba (hot p x) (skip q) = _ , skip (+-cancelˡ-≤ _ _ _ q) , hot p x
exchange {b = b} {k = k} {l = l} ba (hot {c = c} p x) (raise q y) rewrite swap l k c =
  let _ , u , v = exchange ba x y
  in _ , raise (+-cancelˡ-< k _ _ q) u , hot (grow p) v
  where
  le : ∀ l c → c ≤ l + c
  le zero c = ≤-refl
  le (suc l) c = m≤n⇒m≤1+n (le l c)
  grow : ∀ {j} → Hot b c j → Hot b (l + c) j
  grow (base r) = base (≤-trans r (le l c))
  grow (above r) = above (≤-trans r (le l c))

bump : ℕ → Signal → Signal
bump k low = low
bump k (high r) = high (k + r)

relay : ∀ k → Relay (k + c) i (bump k s) t → ∃ λ r → Relay c i s r × t ≡ bump k r
relay {s = low} k plain = _ , plain , refl
relay {s = high _} k pass = _ , pass , refl
relay {s = high _} k renew = _ , renew , refl
relay {s = high _} k (bypass p) = _ , bypass (+-cancelˡ-≤ k _ _ p) , refl

large : ∀ k → k + a < k + c → a < c
large k = +-cancelˡ-< k _ _

unplug : Hot b a i → Shift f b k g h → Shift f b k x y → Plug (k + a) i h y z s →
         ∃₂ λ u r → Plug a i g x u r × Shift f b k u z × s ≡ bump k r
unplug {k = k} a₁ _ (cold p) q =
  ⊥-elim (≤⇒≯ (≤-trans (weak a₁) (m≤n+m _ k)) (proj₁ (outer-plug p q)))
unplug {k = k} a₁ _ (sealed (_ , lt , p) _) q =
  ⊥-elim (≤⇒≯ (≤-trans (<⇒≤ lt) (+-monoʳ-≤ k (weak a₁))) (proj₁ (outer-plug p q)))
unplug a₁ g (fork x y) (right p) =
  let _ , _ , q , w , e = unplug a₁ g y p in _ , _ , right q , fork x w , e
unplug {k = k} a₁ g (hot _ _) (put p) = _ , _ , put (large k p) , hot a₁ g , refl
unplug {a = a} {k = k} a₁ g (hot {c = c} p _) (lift {k = l} refl q eq m) =
  let _ , u , v = exchange (weak a₁) g m
      inc = +-cancelˡ-≡ k _ _ (trans eq (swap l k a))
  in _ , _ , lift refl (large k q) inc u , hot (base (weak p)) v , refl
unplug {k = k} a₁ g (hot p x) (down q s y) with unplug a₁ g x y
... | _ , r , u , v , refl with relay {s = r} k s
... | _ , w , eq = _ , _ , down (large k q) w u , hot p v , eq
