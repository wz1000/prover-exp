{-# OPTIONS --safe #-}

-- Evaluation at some depth, put together from its parts, and PX code
-- written with names for its variables.
module Shared.Difference.Omega.PX.Run where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; suc; _⊔_; _≤_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-trans)
open import Data.Product using (Σ; _,_)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Syntax
open import Shared.Evaluation.Evaluation
open import Shared.Evaluation.Decision using (value; sound)
open import Shared.Evaluation.Depth using (depth; numeric-run)

private
  variable
    r s a b c e f g t u v w x y : Tree

infix 4 _⊢_⇓_
_⊢_⇓_ : Tree → Tree → Tree → Set
r ⊢ c ⇓ v = Σ Tree λ k → Evalᵣ k r c v

-- The closure f, applied to w, gives v.
Gives : Tree → Tree → Tree → Set
Gives f w v = Nil ⊢ CApp (CQuote f) (CQuote w) ⇓ v

private
  level : r ⊢ c ⇓ v → ℕ
  level (k , _) = depth k

  lift : ∀ n (p : r ⊢ c ⇓ v) → level p ≤ n → Evalᵣ (numeral n) r c v
  lift n (k , p) le = raise le (numeric-run p)

  join : ∀ i j → i ≤ i ⊔ j
  join = m≤m⊔n

  join′ : ∀ i j → j ≤ i ⊔ j
  join′ = m≤n⊔m

  first : ∀ i j d → i ≤ i ⊔ j ⊔ d
  first i j d = ≤-trans (join i j) (join (i ⊔ j) d)

  second : ∀ i j d → j ≤ i ⊔ j ⊔ d
  second i j d = ≤-trans (join′ i j) (join (i ⊔ j) d)

  third : ∀ i j d → d ≤ i ⊔ j ⊔ d
  third i j d = join′ (i ⊔ j) d

-- Code without applications, whose value can be computed.
computed : value Zero r c ≡ just v → r ⊢ c ⇓ v
computed {r} {c} found = Zero , sound Zero r c found

computedAt : ∀ n → value (numeral n) r c ≡ just v → r ⊢ c ⇓ v
computedAt {r} {c} n found = numeral n , sound (numeral n) r c found

quoteᵉ : r ⊢ CQuote v ⇓ v
quoteᵉ = Zero , quote′

pairᵉ : r ⊢ a ⇓ x → r ⊢ b ⇓ y → r ⊢ CPair a b ⇓ (x ∙ y)
pairᵉ p q = let i = level p ; j = level q in
  numeral (i ⊔ j) , pair (lift _ p (join i j)) (lift _ q (join′ i j))

letᵉ : r ⊢ a ⇓ u → (u ∙ r) ⊢ b ⇓ v → r ⊢ CLet a b ⇓ v
letᵉ p q = let i = level p ; j = level q in
  numeral (i ⊔ j) , let′ (lift _ p (join i j)) (lift _ q (join′ i j))

pairsᵉ : r ⊢ s ⇓ (x ∙ y) → (x ∙ y ∙ r) ⊢ a ⇓ v → r ⊢ CSplit s a b ⇓ v
pairsᵉ p q = let i = level p ; j = level q in
  numeral (i ⊔ j) , split-pair (lift _ p (join i j)) (lift _ q (join′ i j))

atomᵉ : ∀ {n} → r ⊢ s ⇓ atom n → r ⊢ b ⇓ v → r ⊢ CSplit s a b ⇓ v
atomᵉ p q = let i = level p ; j = level q in
  numeral (i ⊔ j) , split-atom (lift _ p (join i j)) (λ _ _ ()) (lift _ q (join′ i j))

sameᵉ : r ⊢ a ⇓ x → r ⊢ b ⇓ x → r ⊢ t ⇓ v → r ⊢ CEq a b t e ⇓ v
sameᵉ p q w = let i = level p ; j = level q ; d = level w in
  numeral (i ⊔ j ⊔ d) , eq-same (lift _ p (first i j d)) (lift _ q (second i j d)) (lift _ w (third i j d))

otherᵉ : r ⊢ a ⇓ x → r ⊢ b ⇓ y → x ≢ y → r ⊢ e ⇓ v → r ⊢ CEq a b t e ⇓ v
otherᵉ p q differ w = let i = level p ; j = level q ; d = level w in
  numeral (i ⊔ j ⊔ d) , eq-different (lift _ p (first i j d)) (lift _ q (second i j d)) differ
    (lift _ w (third i j d))

appᵉ : r ⊢ f ⇓ Clo s b → r ⊢ a ⇓ u → (u ∙ s) ⊢ b ⇓ v → r ⊢ CApp f a ⇓ v
appᵉ p q w = let i = level p ; j = level q ; d = level w in
  numeral (suc (i ⊔ j ⊔ d)) ,
    app (lift _ p (first i j d)) (lift _ q (second i j d)) (lift _ w (third i j d))

gives : (w ∙ s) ⊢ b ⇓ v → Gives (Clo s b) w v
gives body = appᵉ quoteᵉ quoteᵉ body

-- A call to a closure whose behaviour is known.
callᵉ : r ⊢ f ⇓ g → r ⊢ a ⇓ w → Gives g w v → r ⊢ CApp f a ⇓ v
callᵉ p q (_ , app quote′ quote′ body) = appᵉ p q (_ , body)

-- The same, with the parts that need no application computed.
step : value Zero r s ≡ just (x ∙ y) → (x ∙ y ∙ r) ⊢ a ⇓ v → r ⊢ CSplit s a b ⇓ v
step found p = pairsᵉ (computed found) p

ends : value Zero r a ≡ just Nil → r ⊢ t ⇓ v → r ⊢ CEq a (CQuote Nil) t e ⇓ v
ends found p = sameᵉ (computed found) quoteᵉ p

fails : value Zero r a ≡ just x → x ≢ Nil → r ⊢ CEq a (CQuote Nil) t (CQuote Nil) ⇓ Nil
fails found differ = otherᵉ (computed found) quoteᵉ differ quoteᵉ

invoke : value Zero r f ≡ just g → value Zero r a ≡ just w → Gives g w v → r ⊢ CApp f a ⇓ v
invoke found found′ p = callᵉ (computed found) (computed found′) p

unique : r ⊢ c ⇓ v → r ⊢ c ⇓ w → v ≡ w
unique (_ , p) (_ , q) = deterministic p q

-- Programs with named variables, compiled to de Bruijn indices.
data Px : Set where
  V : String → Px
  K : Tree → Px
  _⊗_ _⋆_ : Px → Px → Px
  bind : String → Px → Px → Px
  split : Px → String → String → Px → Px → Px
  same : Px → Px → Px → Px → Px

infixr 5 _⊗_
infixl 6 _⋆_

position : List String → String → Tree
position [] x = atom "unbound"
position (y ∷ names) x with x ≟ˢ y
... | yes _ = Zero
... | no _ = Succ (position names x)

compile : List String → Px → Tree
compile names (V x) = CVar (position names x)
compile names (K t) = CQuote t
compile names (a ⊗ b) = CPair (compile names a) (compile names b)
compile names (f ⋆ a) = CApp (compile names f) (compile names a)
compile names (bind x a b) = CLet (compile names a) (compile (x ∷ names) b)
compile names (split s x y a b) = CSplit (compile names s) (compile (x ∷ y ∷ names) a) (compile names b)
compile names (same a b t e) = CEq (compile names a) (compile names b) (compile names t) (compile names e)

-- A closed program of one argument.
program : Px → Tree
program body = Clo Nil (compile ("arg" ∷ []) body)
