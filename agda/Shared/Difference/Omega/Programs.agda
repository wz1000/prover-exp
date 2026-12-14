{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Programs where

open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_; _++_; length; lookup; filter; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using
  (∈-filter⁺; ∈-cartesianProductWith⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≤?_; _<?_; s≤s)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; ≤-trans; +-suc; +-identityʳ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)

infixr 6 _·_
data Tree : Set where
  ø : Tree
  _·_ : Tree → Tree → Tree

size : Tree → ℕ
size ø = 0
size (x · y) = suc (size x + size y)

short : ℕ → List Tree
short zero = ø ∷ []
short (suc k) = ø ∷ filter (λ e → size e ≤? suc k)
  (cartesianProductWith _·_ (short k) (short k))

listed : ∀ k e → size e ≤ k → e ∈ short k
listed zero ø _ = here refl
listed (suc k) ø _ = here refl
listed (suc k) (x · y) (s≤s le) = there
  (∈-filter⁺ (λ e → size e ≤? suc k)
    (∈-cartesianProductWith⁺ _·_
      (listed k x (≤-trans (m≤m+n _ _) le))
      (listed k y (≤-trans (m≤n+m (size y) (size x)) le))) (s≤s le))

locate : ∀ {A : Set} {x : A} {xs : List A} → x ∈ xs → ∃ λ i → lookup xs i ≡ x
locate (here refl) = Fin.zero , refl
locate (there p) with locate p
... | i , eq = Fin.suc i , eq

num : ℕ → Tree
num zero = ø
num (suc n) = ø · num n

items : Tree → List Tree
items ø = []
items (x · xs) = x ∷ items xs

nat : Tree → ℕ
nat x = length (items x)

decode : ∀ n → nat (num n) ≡ n
decode zero = refl
decode (suc n) rewrite decode n = refl

append : Tree → Tree → Tree
append ø ys = ys
append (x · xs) ys = x · append xs ys

items-append : ∀ xs ys → items (append xs ys) ≡ items xs ++ items ys
items-append ø ys = refl
items-append (x · xs) ys rewrite items-append xs ys = refl

left right : Tree → Tree
left ø = ø
left (x · _) = x
right ø = ø
right (_ · y) = y

-- Optional ranks use the left half of a nonempty tree.
read : Tree → Maybe ℕ
read ø = nothing
read (x · _) = just (nat x)

write : Maybe ℕ → Tree
write nothing = ø
write (just n) = num n · ø

read-write : ∀ r → read (write r) ≡ r
read-write nothing = refl
read-write (just n) rewrite decode n = refl

better : Maybe ℕ → Maybe ℕ → Maybe ℕ
better old nothing = old
better nothing (just q) = just q
better (just r) (just q) with q <? r
... | yes _ = just q
... | no _ = just r

select : {A : Set} → Maybe ℕ → A → A → A → A
select nothing a i j = a
select (just r) a i j with r mod 2
... | Fin.zero = i
... | Fin.suc _ = j

iterate : (Tree → Tree) → (Tree → Tree) → Tree → ℕ → Tree
iterate base step x zero = base x
iterate base step x (suc k) = step ((x · num k) · iterate base step x k)

_≟_ : (x y : Tree) → Dec (x ≡ y)
ø ≟ ø = yes refl
ø ≟ (_ · _) = no λ ()
(_ · _) ≟ ø = no λ ()
(x · y) ≟ (u · v) with x ≟ u | y ≟ v
... | yes refl | yes refl = yes refl
... | no ne | _ = no λ { refl → ne refl }
... | _ | no ne = no λ { refl → ne refl }

module Inclusion {A : Set} (_≟_ : (x y : A) → Dec (x ≡ y)) where
  open import Data.List.Membership.DecPropositional _≟_ using (_∈?_)

  included : (F xs : List A) → Dec (∀ x → x ∈ F → x ∈ xs)
  included [] xs = yes λ x ()
  included (x ∷ F) xs with x ∈? xs | included F xs
  ... | yes h | yes t = yes λ { _ (here refl) → h ; y (there i) → t y i }
  ... | no ne | _ = no λ all → ne (all x (here refl))
  ... | _ | no ne = no λ all → ne (λ y i → all y (there i))

open Inclusion _≟_ public

fold : Tree → (Tree → Tree) → Tree → Tree
fold z f ø = z
fold z f (x · y) = f (fold z f x · fold z f y)

diagonal : ℕ → ℕ × ℕ
diagonal zero = 0 , 0
diagonal (suc s) with diagonal s
... | zero , j = suc j , 0
... | suc i , j = i , suc j

Reaches : ℕ → ℕ → Set
Reaches i j = ∃ λ s → diagonal s ≡ (i , j)

along : ∀ i j → Reaches (i + j) 0 → Reaches i j
along i zero hit rewrite +-identityʳ i = hit
along i (suc j) hit rewrite +-suc i j with along (suc i) j hit
... | s , eq = suc s , step
  where
    step : diagonal (suc s) ≡ (i , suc j)
    step rewrite eq = refl

origin : ∀ i → Reaches i 0
origin zero = 0 , refl
origin (suc i) with along 0 i (origin i)
... | s , eq = suc s , step
  where
    step : diagonal (suc s) ≡ (suc i , 0)
    step rewrite eq = refl

reached : ∀ i j → Reaches i j
reached i j = along i j (origin (i + j))

unpair : Tree → Tree
unpair t = let i , j = diagonal (nat t) in num i · num j

ifSubset : Tree → Tree → Tree → Tree
ifSubset x a b with included (items (left x)) (items (right x))
... | yes _ = a
... | no _ = b

-- An untyped primitive-recursive language. A program sees one tree.
run : Tree → Tree → Tree
run ø x = x
run (_ · ø) x = ø
run (tag · f · g) x with nat tag
... | 0 = f
... | 1 = left x
... | 2 = right x
... | 3 = run f (run g x)
... | 4 = run f x · run g x
... | 5 = iterate (run f) (run g) (left x) (nat (right x))
... | 6 = append (run f x) (run g x)
... | 7 = write (better (read (run f x)) (read (run g x)))
... | 8 = select (read (run f x)) (left (run g x)) (left (right (run g x))) (right (right (run g x)))
... | 9 = fold (run f ø) (run g) x
... | 10 = ifSubset x (run f x) (run g x)
... | 11 = unpair x
... | _ = ø

const : Tree → Tree
const t = ø · t · ø

fst snd : Tree
fst = num 1 · ø · ø
snd = num 2 · ø · ø

infixr 7 _∘_
_∘_ pair loop join minRank branch foldTree subset : Tree → Tree → Tree
f ∘ g = num 3 · f · g
pair f g = num 4 · f · g
loop f g = num 5 · f · g
join f g = num 6 · f · g
minRank f g = num 7 · f · g
branch f g = num 8 · f · g
foldTree f g = num 9 · f · g
subset f g = num 10 · f · g

diagonalPair : Tree
diagonalPair = num 11 · ø · ø
