{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Simulation where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Support
open import Shared.Ordinals.Binary.Shift
open import Data.Nat.Properties using (+-monoʳ-<; +-cancelˡ-≡; m≤n+m)

private
  variable
    a b c d m n r k l : ℕ
    x y z h g u v w : F
    i j : Bit
    α : Rank
    f : Trace
    s t : Signal

recover : b < k + b → b ≤ c → Shift f b k x (node m i y) → m ≡ k + c →
          ∃ λ g → x ≡ node c i g × Shift f b k g y
recover p q (cold (root u)) refl = ⊥-elim (≤⇒≯ (≤-trans (+-monoʳ-≤ _ q) u) p)
recover {k = k} p q (hot _ r) eq with +-cancelˡ-≡ k _ _ eq
... | refl = _ , refl , r
recover p q (sealed (r , lt , root u) _) refl =
  ⊥-elim (≤⇒≯ (≤-trans (+-monoʳ-≤ _ q) u) lt)

consume : Small (k + b) y → Budget f (k + b) y α → E (k + b) z y → Seen f z →
          ∃ λ u → Move (stone α) u × Shift f b k u z
consume (r , lt , p) room₁ m seen =
  let _ , q , t = spend room₁ m seen in _ , tick q , sealed (r , lt , outer-step p m) t

pull : b < k + b → Shift f b k x y → (m : Move y z) → Covers f (internal m) →
       ∃ λ u → Move x u × Shift f b k u z
pull lt (cold p) m _ = _ , m , cold (outer-move p m)
pull lt (sealed p q) m seen = consume p q (local m) (seen [])
pull lt (fork x _) drop _ = _ , drop , x
pull lt (fork x y) (last m) seen =
  let _ , u , v = pull lt y m (λ l → seen (O ∷ l)) in _ , last u , fork x v
pull lt (hot _ _) erase _ = _ , erase , cold nil
pull lt (hot _ _) hide _ = _ , hide , cold inert
pull lt (hot p x) (under n m) seen =
  let _ , u , v = pull lt x m (λ l → seen (O ∷ l)) in _ , under n u , parallel n (hot p v)
pull lt (hot p x) (next m q) seen with pull lt (hot p x) m (λ l → seen (O ∷ l))
... | _ , u , v with recover lt (weak p) v refl
... | _ , refl , w =
  let _ , _ , r , t , _ = unplug p w x q in _ , next u r , hot p t

data Light (b : ℕ) : Signal → Set where
  plain : Light b low
  weakly : m ≤ b → Light b (high m)

small-signal : Outer b x → Plug a i h x y s → ∃ λ r → Plug a i h x y r × Light b r
small-signal (root _) (put p) = _ , put p , plain
small-signal (root p) (lift q u v w) = _ , lift q u v w , weakly p
small-signal (pair _ p) (right q) =
  let _ , r , t = small-signal p q in _ , right r , t
small-signal (root _) (down q plain r) = _ , down q plain r , plain
small-signal (root p) (down q pass r) = _ , down q renew r , weakly p
small-signal (root p) (down q renew r) = _ , down q renew r , weakly p
small-signal (root p) (down q (bypass u) r) = _ , down q (bypass u) r , weakly (≤-trans u p)

through : ∀ i → b ≤ c → Light b s → Relay c i s s
through _ _ plain = plain
through O q (weakly p) = bypass (≤-trans p q)
through I q (weakly _) = pass

data Result (f : Trace) (b k a : ℕ) (i : Bit) (h x y z : F) (s : Signal) : Set where
  act : Move x u → Shift f b k u z → Result f b k a i h x y z s
  use : a < b → Plug a i h x u t → Light b t → Shift f b k u z → Result f b k a i h x y z s
  blocked : s ≡ high r → k + b < r → ¬ Outer (k + b) y → Result f b k a i h x y z s

sibling : Shift f b k u v → Result f b k a i h x y z s →
          Result f b k a i h (u ⊕ x) (v ⊕ y) (v ⊕ z) s
sibling l (act m q) = act (last m) (fork l q)
sibling l (use p m r q) = use p (right m) r (fork l q)
sibling l (blocked eq p q) = blocked eq p λ where (pair _ r) → q r

too-large : k + b < n → Relay (k + c) j (high n) s → Hot b c j →
            ∃ λ r → s ≡ high r × k + b < r × k + b < k + c
too-large {k = k} p pass (above r) = _ , refl , p , +-monoʳ-< k r
too-large {k = k} _ renew (above r) = _ , refl , +-monoʳ-< k r , +-monoʳ-< k r
too-large p (bypass q) _ = _ , refl , p , ≤-trans p q

up : Hot b c j → Relay (k + c) j s t → Result f b k a i h x y z s →
     Result f b k a i h (node c j x) (node (k + c) j y) (node (k + c) j z) t
up p _ (act m q) = act (under zero m) (hot p q)
up p _ (use a₁ m r q) =
  use a₁ (down (≤-trans a₁ (weak p)) (through _ (weak p) r) m) r (hot p q)
up p l (blocked refl lt _) =
  let _ , eq , u , v = too-large lt l p in blocked eq u λ where (root q) → ≤⇒≯ q v

outside : Classical → Shift f b k x y → funds (k + b) a i h →
          (m : Plug a i h y z s) → Covers f (external m) → Result f b k a i h x y z s
outside _ (cold p) _ m _ =
  let lt , q = outer-plug p m
      _ , u , v = small-signal p m
  in use lt u v (cold q)
outside _ (sealed p q) credit m seen =
  let _ , u , v = consume p q (grant credit m) (seen []) in act u v
outside em (fork p q) credit (right m) seen =
  sibling p (outside em q credit m (λ l → seen (O ∷ l)))
outside {b = b} {k = k} em (hot _ _) credit (put _) _ =
  let lt , w = cash {k + b} credit
      _ , q = pack em _ (transfer {d = k + b} (root ≤-refl) w)
  in act hide (sealed (_ , lt , root ≤-refl) q)
outside {k = k} _ (hot p _) _ (lift _ _ _ _) _ =
  let lt = +-monoʳ-< k (bright p) in blocked refl lt λ where (root q) → ≤⇒≯ q lt
outside em (hot p q) credit (down _ l m) seen =
  up p l (outside em q credit m (λ j → seen (O ∷ j)))

apply-result : Outer (k + b) y → funds (k + b) a i h → Result f b k a i h x y z s →
               ∃ λ u → E b u x × Shift f b k u z
apply-result _ _ (act m q) = _ , local m , q
apply-result _ credit (use p m _ q) = _ , grant (fund p (proj₂ (cash credit))) m , q
apply-result p _ (blocked _ _ noBound) = ⊥-elim (noBound p)

simulate : Classical → b < k + b → W b x → Shift f b k x y → Outer (k + b) y →
           Acc (Limited f (k + b)) y
simulate em lt (acc rec) s bound = acc λ where
  (local m , seen) →
    let _ , u , v = pull lt s m seen
    in simulate em lt (rec (local u)) v (outer-move bound m)
  (grant credit m , seen) →
    let _ , u , v = apply-result bound credit (outside em s credit m seen)
    in simulate em lt (rec u) v (proj₂ (outer-plug bound m))

raise-root : Classical → a < m → m ≡ k + a → Paint a k g h → W a (node a O g) → W d (node m O h)
raise-root em lt refl p w = transfer (root ≤-refl)
  (reflect em (λ f → simulate em lt w (hot (base ≤-refl) (start p)) (root ≤-refl)))

root-move : (∀ {y} → E (suc b) y x → W b (node b i y)) →
            Move (node b i x) z → W b z
root-move _ erase = empty
root-move _ hide = stone-safe _
root-move ih (under n m) = many n (ih (local m))
root-move ih (next m q) =
  ih (grant (inj₂ (refl , root-move ih m)) q)

root-safe : Classical → W (suc b) x → W b (node b i x)
root-safe em (acc rec) = acc λ where
  (local m) → root-move (λ q → root-safe em (rec q)) m
  (grant p (put _)) → transfer (root ≤-refl) (proj₂ (cash p))
  (grant p (lift refl lt eq m)) → raise-root em lt eq m (proj₂ (cash p))
  (grant p (down _ _ q)) → root-safe em (rec (grant (inj₁ p) q))

all-forests : Classical → ∀ d x → W d x
all-forests em d ε = empty
all-forests em d (x ⊕ y) = merge (all-forests em d x) (all-forests em d y)
all-forests em d (node b i x) =
  transfer (root ≤-refl) (root-safe em (all-forests em (suc b) x))
all-forests em d (stone α) = stone-safe α

graft-induction : Classical → (P : F → Set) →
                  (∀ x → (∀ {y} → Move x y → P y) → P x) → ∀ x → P x
graft-induction em P step x = go x (all-forests em 0 x)
  where
  go : ∀ y → W 0 y → P y
  go y (acc rec) = step y λ m → go _ (rec (local m))
