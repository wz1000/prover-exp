{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Forest where

open import Data.Empty using (⊥; ⊥-elim) public
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; z≤n; s≤s; _≤?_) public
open import Data.Nat.Properties using
  (≤-refl; ≤-antisym; ≤-trans; m≤n⇒m≤1+n; <⇒≤; ≤⇒≯; ≰⇒>; ≤-pred; +-monoʳ-≤; +-cancelˡ-≤; +-assoc) public
open import Data.Product using (∃; ∃₂; ∃-syntax; _×_; _,_; proj₁; proj₂) public
open import Data.Sum using (_⊎_; inj₁; inj₂) public
open import Data.Unit using (⊤; tt) public
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; sym; trans) public
open import Relation.Nullary using (Dec; yes; no; ¬_) public
open import Induction.WellFounded using (Acc; acc) public

open import Data.List.Base using (List; []; _∷_) public

data Bit : Set where O I : Bit

Index = ℕ × List Bit

data Rank : Set where
  stop : Rank
  sup : (Index → Rank) → Rank

data _◁_ : Rank → Rank → Set where
  branch : ∀ {f} i → f i ◁ sup f

infixr 5 _⊕_

data F : Set where
  ε : F
  _⊕_ : F → F → F
  node : ℕ → Bit → F → F
  stone : Rank → F

copies : ℕ → F → F
copies zero    x = x
copies (suc n) x = copies n x ⊕ x

private
  variable
    a b c d e m n r s k : ℕ
    x y z h g u v : F
    i j : Bit
    α β : Rank

data Paint (b k : ℕ) : F → F → Set where
  nil : Paint b k ε ε
  inert : Paint b k (stone α) (stone α)
  pair : Paint b k x y → Paint b k u v → Paint b k (x ⊕ u) (y ⊕ v)
  skip : c ≤ b → Paint b k (node c i g) (node c i g)
  raise : b < c → Paint b k g h → Paint b k (node c i g) (node (k + c) i h)

paint : ∀ b k x → ∃ (Paint b k x)
paint b k ε = _ , nil
paint b k (x ⊕ y) = _ , pair (proj₂ (paint b k x)) (proj₂ (paint b k y))
paint b k (stone _) = _ , inert
paint b k (node c _ g) with c ≤? b
... | yes p = _ , skip p
... | no p = _ , raise (≰⇒> p) (proj₂ (paint b k g))

data Signal : Set where
  low : Signal
  high : ℕ → Signal

private variable s₁ s₂ : Signal

data Relay : ℕ → Bit → Signal → Signal → Set where
  plain : Relay c i low low
  pass : Relay c I (high r) (high r)
  renew : Relay c I (high r) (high c)
  bypass : r ≤ c → Relay c O (high r) (high r)

data Plug (a : ℕ) (i : Bit) (h : F) : F → F → Signal → Set where
  put : a < m → Plug a i h (node m j g) (node a i h) low
  lift : i ≡ O → a < m → m ≡ k + a → Paint a k h z →
         Plug a i h (node m I g) (node m O z) (high m)
  right : Plug a i h x y s₁ → Plug a i h (g ⊕ x) (g ⊕ y) s₁
  down : a < c → Relay c j s₁ s₂ → Plug a i h x y s₁ →
         Plug a i h (node c j x) (node c j y) s₂

data Move : F → F → Set where
  drop : Move (x ⊕ y) x
  last : Move y z → Move (x ⊕ y) (x ⊕ z)
  erase : Move (node c i x) ε
  hide : Move (node c i x) (stone α)
  fade : Move (stone α) ε
  tick : β ◁ α → Move (stone α) (stone β)
  under : ∀ n → Move x y → Move (node c i x) (copies n (node c i y))
  next : Move (node c i x) (node c i h) → Plug c i h x y s₁ →
         Move (node c i x) (node c i y)

data Outer (b : ℕ) : F → Set where
  nil : Outer b ε
  inert : Outer b (stone α)
  pair : Outer b x → Outer b y → Outer b (x ⊕ y)
  root : c ≤ b → Outer b (node c i x)

outer-copies : ∀ n → Outer b x → Outer b (copies n x)
outer-copies zero p = p
outer-copies (suc n) p = pair (outer-copies n p) p

outer-move : Outer b x → Move x y → Outer b y
outer-move (pair p _) drop = p
outer-move (pair p q) (last r) = pair p (outer-move q r)
outer-move (root _) erase = nil
outer-move (root _) hide = inert
outer-move inert fade = nil
outer-move inert (tick _) = inert
outer-move (root p) (under n _) = outer-copies n (root p)
outer-move (root p) (next _ _) = root p

outer-plug : Outer b x → Plug a i h x y s₁ → a < b × Outer b y
outer-plug (root p) (put q) = ≤-trans q p , root (≤-trans (<⇒≤ q) p)
outer-plug (root p) (lift _ q _ _) = ≤-trans q p , root p
outer-plug (pair p q) (right r) =
  let u , v = outer-plug q r in u , pair p v
outer-plug (root p) (down q _ _) = ≤-trans q p , root p

paint-below : Outer b x → b ≤ c → Paint c k x y → x ≡ y
paint-below nil _ nil = refl
paint-below inert _ inert = refl
paint-below (pair p q) le (pair u v)
  rewrite paint-below p le u | paint-below q le v = refl
paint-below (root _) _ (skip _) = refl
paint-below (root p) le (raise gt _) = ⊥-elim (≤⇒≯ (≤-trans p le) gt)

Credit : Set₁
Credit = ℕ → Bit → F → Set

data Step (G : Credit) : F → F → Set where
  local : Move x y → Step G y x
  grant : G a i h → Plug a i h x y s₁ → Step G y x

funds : ℕ → Credit
funds zero a i h = ⊥
funds (suc b) a i h = funds b a i h ⊎ (a ≡ b × Acc (Step (funds b)) (node b i h))

E : ℕ → F → F → Set
E b = Step (funds b)

W : ℕ → F → Set
W b = Acc (E b)

fund : a < b → W a (node a i h) → funds b a i h
fund {a} {suc b} p w with a ≤? b | b ≤? a
... | no q | _ = ⊥-elim (q (≤-pred p))
... | yes q | yes r rewrite ≤-antisym q r = inj₂ (refl , w)
... | yes _ | no r = inj₁ (fund (≰⇒> r) w)

cash : funds b a i h → a < b × W a (node a i h)
cash {zero} ()
cash {suc b} (inj₁ p) = let q , w = cash {b} p in m≤n⇒m≤1+n q , w
cash {suc b} (inj₂ (refl , w)) = ≤-refl , w

outer-step : ∀ {G} → Outer b x → Step G y x → Outer b y
outer-step p (local m) = outer-move p m
outer-step p (grant _ m) = proj₂ (outer-plug p m)

transfer : Outer b x → W b x → W d x
transfer p (acc rec) = acc λ where
  (local m) → transfer (outer-move p m) (rec (local m))
  (grant q m) →
    let lt , nextBound = outer-plug p m
    in transfer nextBound (rec (grant (fund lt (proj₂ (cash q))) m))

empty : W d ε
empty = acc λ where (local ()) ; (grant _ ())

merge : W d x → W d y → W d (x ⊕ y)
merge p (acc rec) = acc λ where
  (local drop) → p
  (local (last m)) → merge p (rec (local m))
  (grant q (right m)) → merge p (rec (grant q m))

many : ∀ n → W d x → W d (copies n x)
many zero p = p
many (suc n) p = merge (many n p) p

stone-safe : ∀ α → W d (stone α)
stone-safe stop = acc λ where
  (local fade) → empty
  (local (tick ()))
  (grant _ ())
stone-safe (sup f) = acc λ where
  (local fade) → empty
  (local (tick (branch i))) → stone-safe (f i)
  (grant _ ())
