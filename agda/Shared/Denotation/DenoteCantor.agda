{-# OPTIONS --safe #-}

-- The notations of theories/Shared/Ordinals/ordinals.px are the ordinals below ε₀.
--
-- isOrdinal and precedes are transcribed as functions on trees, in the
-- way of DenoteLists. A notation lists the exponents of a Cantor normal
-- form, the greatest first, and is read as that normal form (Cantor).
-- The reading is an isomorphism of orders between the trees isOrdinal
-- accepts, ordered by precedes, and the ordinals below ε₀ (Cantor.O): it
-- keeps and reflects the order, and every ordinal below ε₀ is read from
-- one notation. So the order of the notations is a well-order of order
-- type ε₀.
module Shared.Denotation.DenoteCantor where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)

open import Shared.Ordinals.Cantor as Cantor using (O; ⟨_∣_⟩; cnf; normal; _<_; lt; wf)
open import Shared.Ordinals.Cantor as Cantor using (Cnf; 𝟎; ω^_+_; _<ᶜ_; zero<; head<; tail<; Normal; ω^_+_[_]; 𝟎≤; compare)
import Shared.Ordinals.Cantor as C
open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil)

-- theories/Shared/Ordinals/ordinals.px
--
-- def rec precedes = fun a b ->
--   case b of
--     { y :: ys ->
--         case a of
--           { x :: xs -> if precedes x y then True else (if x == y then precedes xs ys else False)
--           ; _ -> True
--           }
--     ; _ -> False
--     }
precedes : Tree → Tree → Bool
precedes a (atom _) = false
precedes (atom _) (y ∙ ys) = true
precedes (x ∙ xs) (y ∙ ys) = if precedes x y then true else (if x == y then precedes xs ys else false)

-- def atMost = fun a b -> if a == b then True else precedes a b
atMost : Tree → Tree → Bool
atMost a b = if a == b then true else precedes a b

-- def bounds = fun x rest -> case rest of { y :: ys -> atMost y x ; _ -> True }
bounds : Tree → Tree → Bool
bounds x (y ∙ ys) = atMost y x
bounds x (atom _) = true

-- def rec isOrdinal = fun a ->
--   case a of
--     { [] -> True
--     ; x :: xs -> both (isOrdinal x) (both (bounds x xs) (isOrdinal xs))
--     ; _ -> False
--     }
isOrdinal : Tree → Bool
isOrdinal (atom s) = atom s == Nil
isOrdinal (x ∙ xs) = both (isOrdinal x) (both (bounds x xs) (isOrdinal xs))

-- They are the lists over the notations themselves (exponentiation.px).

precedes-lexBelow : ∀ a b → precedes a b ≡ lexBelow precedes a b
precedes-lexBelow a (atom _) = refl
precedes-lexBelow (atom _) (y ∙ ys) = refl
precedes-lexBelow (x ∙ xs) (y ∙ ys) =
  cong (λ r → if precedes x y then true else (if x == y then r else false)) (precedes-lexBelow xs ys)

bounds-boundedBy : ∀ x xs → bounds x xs ≡ boundedBy precedes x xs
bounds-boundedBy x (y ∙ ys) = refl
bounds-boundedBy x (atom _) = refl

isOrdinal-isDescending : ∀ a → isOrdinal a ≡ isDescending isOrdinal precedes a
isOrdinal-isDescending (atom s) = refl
isOrdinal-isDescending (x ∙ xs) =
  cong₂ (λ b r → both (isOrdinal x) (both b r)) (bounds-boundedBy x xs) (isOrdinal-isDescending xs)

-- The reading, and the notation of a normal form.

cantor : Tree → Cnf
cantor (atom _) = 𝟎
cantor (x ∙ xs) = ω^ cantor x + cantor xs

tree : Cnf → Tree
tree 𝟎 = Nil
tree (ω^ a + b) = tree a ∙ tree b

cantor-tree : ∀ a → cantor (tree a) ≡ a
cantor-tree 𝟎 = refl
cantor-tree (ω^ a + b) = cong₂ ω^_+_ (cantor-tree a) (cantor-tree b)

tree-cantor : ∀ t → isOrdinal t ≡ true → tree (cantor t) ≡ t
tree-cantor (atom s) e = sym (same e)
tree-cantor (x ∙ xs) e with both-true (isOrdinal x) e
... | ex , e′ with both-true (bounds x xs) e′
...   | _ , exs = cong₂ _∙_ (tree-cantor x ex) (tree-cantor xs exs)

private
  tail≡ : ∀ {a a′ b d} → a ≡ a′ → b <ᶜ d → ω^ a + b <ᶜ ω^ a′ + d
  tail≡ refl q = tail< q

-- What precedes says is so of what the trees are read as, of every tree.
precedes-sound : ∀ s t → precedes s t ≡ true → cantor s <ᶜ cantor t
precedes-sound s (atom _) ()
precedes-sound (atom _) (y ∙ ys) _ = zero<
precedes-sound (x ∙ xs) (y ∙ ys) e with decide (precedes x y)
... | inj₁ p = head< (precedes-sound x y p)
... | inj₂ p with decide (x == y)
...   | inj₁ q = tail≡ (cong cantor (same q)) (precedes-sound xs ys (if-true q (if-false p e)))
...   | inj₂ q with () ← if-false q (if-false p e)

-- And it says so of the notations of normal forms.
precedes-complete : ∀ {a b} → a <ᶜ b → precedes (tree a) (tree b) ≡ true
precedes-complete zero< = refl
precedes-complete (head< p) = by-then (precedes-complete p) refl
precedes-complete {ω^ a + _} (tail< p) with decide (precedes (tree a) (tree a))
... | inj₁ q = by-then q refl
... | inj₂ q = by-else q (by-then (self (tree a)) (precedes-complete p))

ordinal-normal : ∀ t → isOrdinal t ≡ true → Normal (cantor t)
ordinal-normal (atom _) _ = Cantor.𝟎
ordinal-normal (x ∙ xs) e with both-true (isOrdinal x) e
... | ex , e′ with both-true (bounds x xs) e′
...   | eb , exs = ω^ ordinal-normal x ex + ordinal-normal xs exs [ bound xs eb ]
  where
    bound : ∀ xs → bounds x xs ≡ true → C.exp (cantor xs) C.≤ᶜ cantor x
    bound (atom _) _ = 𝟎≤
    bound (y ∙ ys) b with decide (y == x)
    ... | inj₁ q = inj₂ (cong cantor (same q))
    ... | inj₂ q = inj₁ (precedes-sound y x (if-false q b))

normal-ordinal : ∀ {a} → Normal a → isOrdinal (tree a) ≡ true
normal-ordinal Cantor.𝟎 = self Nil
normal-ordinal {ω^ a + b} (ω^ n + m [ e ]) =
  both-intro (normal-ordinal n) (both-intro (bound b e) (normal-ordinal m))
  where
    bound : ∀ b → C.exp b C.≤ᶜ a → bounds (tree a) (tree b) ≡ true
    bound 𝟎 _ = refl
    bound (ω^ c + _) (inj₂ refl) = by-then (self (tree a)) refl
    bound (ω^ c + _) (inj₁ p) with decide (tree c == tree a)
    ... | inj₁ q = by-then q refl
    ... | inj₂ q = by-else q (precedes-complete p)

-- The notations, their order, and what they stand for.

record Notation : Set where
  constructor notation
  field
    written : Tree
    accepted : isOrdinal written ≡ true

open Notation public

infix 4 _≺_

_≺_ : Notation → Notation → Set
s ≺ t = precedes (written s) (written t) ≡ true

⟦_⟧ : Notation → O
⟦ s ⟧ = ⟨ cantor (written s) ∣ ordinal-normal (written s) (accepted s) ⟩

⌜_⌝ : O → Notation
⌜ α ⌝ = notation (tree (cnf α)) (normal-ordinal (normal α))

-- The two are inverse.

⟦⌜_⌝⟧ : ∀ α → cnf ⟦ ⌜ α ⌝ ⟧ ≡ cnf α
⟦⌜ α ⌝⟧ = cantor-tree (cnf α)

⌜⟦_⟧⌝ : ∀ s → written ⌜ ⟦ s ⟧ ⌝ ≡ written s
⌜⟦ s ⟧⌝ = tree-cantor (written s) (accepted s)

-- The order is kept and reflected.

keeps : ∀ {s t} → s ≺ t → ⟦ s ⟧ < ⟦ t ⟧
keeps {s} {t} p = lt (precedes-sound (written s) (written t) p)

reflects : ∀ {s t} → ⟦ s ⟧ < ⟦ t ⟧ → s ≺ t
reflects {s} {t} (lt p) = subst₂ (λ x y → precedes x y ≡ true) ⌜⟦ s ⟧⌝ ⌜⟦ t ⟧⌝ (precedes-complete p)

-- So the notations are a well-order, and a linear one.

wellFounded : WellFounded _≺_
wellFounded s = down s (wf ⟦ s ⟧)
  where
    down : ∀ s → Acc _<_ ⟦ s ⟧ → Acc _≺_ s
    down s (acc r) = acc λ {t} p → down t (r (keeps p))

linear : ∀ s t → s ≺ t ⊎ (written s ≡ written t ⊎ t ≺ s)
linear s t with compare (cantor (written s)) (cantor (written t))
... | C.less p = inj₁ (reflects {s} {t} (lt p))
... | C.more p = inj₂ (inj₂ (reflects {t} {s} (lt p)))
... | C.same e = inj₂ (inj₁ (trans (sym ⌜⟦ s ⟧⌝) (trans (cong tree e) ⌜⟦ t ⟧⌝)))
