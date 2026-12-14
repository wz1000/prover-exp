{-# OPTIONS --safe #-}

-- The list programs of the language, as functions on trees.
--
-- Each function is a transcription of the program of the same name, case
-- for case. A `case t of { x :: xs -> A ; _ -> B }` becomes a clause for a
-- pair and one for an atom; the pattern [] is a test of equality with
-- Nil, as the language compiles it; True and False are the booleans, and
-- `if` tests for True. Every program here answers on every tree, so the
-- order in which the language evaluates arguments makes no difference.
module Shared.Denotation.DenoteLists where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; _≢_)
open import Relation.Nullary using (does)

open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_)
open import Base.Programs.Passed as Passed using (is; is-not; does-so)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil)

infix 4 _==_

-- self/formula.px
--
-- def both = fun a b -> if a then b else False
both : Bool → Bool → Bool
both a b = if a then b else false

-- The test a == b.
_==_ : Tree → Tree → Bool
s == t = does (s ≟ᵗʳᵉᵉ t)

-- theories/Shared/Ordinals/exponentiation.px
--
-- def rec lexBelow = fun l a b ->
--   case b of
--     { y :: ys ->
--         case a of
--           { x :: xs -> if l x y then True else (if x == y then lexBelow l xs ys else False)
--           ; _ -> True
--           }
--     ; _ -> False
--     }
lexBelow : (Tree → Tree → Bool) → Tree → Tree → Bool
lexBelow l a (atom _) = false
lexBelow l (atom _) (y ∙ ys) = true
lexBelow l (x ∙ xs) (y ∙ ys) = if l x y then true else (if x == y then lexBelow l xs ys else false)

-- def noGreaterThan = fun l a b -> if a == b then True else l a b
noGreaterThan : (Tree → Tree → Bool) → Tree → Tree → Bool
noGreaterThan l a b = if a == b then true else l a b

-- def boundedBy = fun l x rest -> case rest of { y :: ys -> noGreaterThan l y x ; _ -> True }
boundedBy : (Tree → Tree → Bool) → Tree → Tree → Bool
boundedBy l x (y ∙ ys) = noGreaterThan l y x
boundedBy l x (atom _) = true

-- def rec isDescending = fun m l a ->
--   case a of
--     { [] -> True
--     ; x :: xs -> both (m x) (both (boundedBy l x xs) (isDescending m l xs))
--     ; _ -> False
--     }
isDescending : (Tree → Bool) → (Tree → Tree → Bool) → Tree → Bool
isDescending m l (atom s) = atom s == Nil
isDescending m l (x ∙ xs) = both (m x) (both (boundedBy l x xs) (isDescending m l xs))

-- Reading answers.

decide : ∀ c → c ≡ true ⊎ c ≡ false
decide true = inj₁ refl
decide false = inj₂ refl

both-true : ∀ a {b} → both a b ≡ true → (a ≡ true) × (b ≡ true)
both-true true e = refl , e

both-intro : ∀ {a b} → a ≡ true → b ≡ true → both a b ≡ true
both-intro refl refl = refl

if-true : ∀ {c t e} → c ≡ true → (if c then t else e) ≡ true → t ≡ true
if-true refl h = h

if-false : ∀ {c t e} → c ≡ false → (if c then t else e) ≡ true → e ≡ true
if-false refl h = h

by-then : ∀ {c t e} → c ≡ true → t ≡ true → (if c then t else e) ≡ true
by-then refl h = h

by-else : ∀ {c t e} → c ≡ false → e ≡ true → (if c then t else e) ≡ true
by-else refl h = h

same : ∀ {s t} → (s == t) ≡ true → s ≡ t
same {s} {t} = is (s ≟ᵗʳᵉᵉ t)

differ : ∀ {s t} → (s == t) ≡ false → s ≢ t
differ {s} {t} = is-not (s ≟ᵗʳᵉᵉ t)

self : ∀ s → (s == s) ≡ true
self s = does-so (s ≟ᵗʳᵉᵉ s) refl

true≢false : true ≢ false
true≢false ()
