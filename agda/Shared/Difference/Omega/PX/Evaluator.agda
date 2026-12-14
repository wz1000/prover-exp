{-# OPTIONS --safe #-}

-- Evaluation within a depth of applications, by the steps a PX program
-- can take: look at the head of the code, check its shape, evaluate the
-- parts. It gives a value exactly when there is an evaluation at the depth.
module Shared.Difference.Omega.PX.Evaluator where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (∃; _×_; _,_)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Syntax
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Evaluation.Evaluation using (Evalᵣ; var-here; var-there; quote′; pair; lam; app;
  let′; split-pair; split-atom; eq-same; eq-different)
open import Shared.Evaluation.Depth using (depth; numeric-run)

private
  variable
    k r c v : Tree

data Tag : Set where
  tVar tQuote tPair tLam tApp tLet tSplit tEq : Tag

-- The heads of code, in the order they are tried.
table : List (String × Tag)
table = ("Var" , tVar) ∷ ("Quote" , tQuote) ∷ ("Pair" , tPair) ∷ ("Lam" , tLam) ∷
  ("App" , tApp) ∷ ("Let" , tLet) ∷ ("Split" , tSplit) ∷ ("Eq" , tEq) ∷ []

name : Tag → String
name tVar = "Var"
name tQuote = "Quote"
name tPair = "Pair"
name tLam = "Lam"
name tApp = "App"
name tLet = "Let"
name tSplit = "Split"
name tEq = "Eq"

find : List (String × Tag) → Tree → Maybe Tag
find [] h = nothing
find ((s , τ) ∷ rest) h with h ≟ᵗʳᵉᵉ atom s
... | yes _ = just τ
... | no _ = find rest h

tag : Tree → Maybe Tag
tag = find table

found : ∀ l h τ → find l h ≡ just τ → ∃ λ s → (s , τ) ∈ l × h ≡ atom s
found ((s , σ) ∷ rest) h τ eq with h ≟ᵗʳᵉᵉ atom s
found ((s , σ) ∷ rest) h .σ refl | yes same = s , here refl , same
... | no _ with found rest h τ eq
...   | s′ , mem , same = s′ , there mem , same

named : ∀ h τ → tag h ≡ just τ → h ≡ atom (name τ)
named h τ eq with found table h τ eq
... | _ , here refl , same = same
... | _ , there (here refl) , same = same
... | _ , there (there (here refl)) , same = same
... | _ , there (there (there (here refl))) , same = same
... | _ , there (there (there (there (here refl)))) , same = same
... | _ , there (there (there (there (there (here refl))))) , same = same
... | _ , there (there (there (there (there (there (here refl)))))) , same = same
... | _ , there (there (there (there (there (there (there (here refl))))))) , same = same

-- Variables are numerals in Z and S.
fetch : Tree → Tree → Maybe Tree
fetch (atom _) n = nothing
fetch (u ∙ r) n with n ≟ᵗʳᵉᵉ Zero
fetch (u ∙ r) n | yes _ = just u
fetch (u ∙ r) (atom _) | no _ = nothing
fetch (u ∙ r) (h ∙ n) | no _ with h ≟ᵗʳᵉᵉ atom "S"
... | yes _ = fetch r n
... | no _ = nothing

twoOf : Tree → Maybe (Tree × Tree)
twoOf (s ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
... | yes _ = just (s , b)
... | no _ = nothing
twoOf _ = nothing

closure : Tree → Maybe (Tree × Tree)
closure (atom _) = nothing
closure (h ∙ t) with h ≟ᵗʳᵉᵉ atom "Clo"
... | yes _ = twoOf t
... | no _ = nothing

mutual
  ev : ℕ → Tree → Tree → Maybe Tree
  ev d r (atom _) = nothing
  ev d r (h ∙ t) with tag h
  ... | nothing = nothing
  ... | just τ = handle τ d r t

  handle : Tag → ℕ → Tree → Tree → Maybe Tree
  handle tVar d r (n ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = fetch r n
  ... | no _ = nothing
  handle tQuote d r (w ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = just w
  ... | no _ = nothing
  handle tPair d r (a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = pairing d r a b
  ... | no _ = nothing
  handle tLam d r (a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = closing d r a b
  ... | no _ = nothing
  handle tApp d r (f ∙ a ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = applying d r f a
  ... | no _ = nothing
  handle tLet d r (a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = letting d r a b
  ... | no _ = nothing
  handle tSplit d r (s ∙ a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = splitting d r s a b
  ... | no _ = nothing
  handle tEq d r (a ∙ b ∙ x ∙ y ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes _ = comparing d r a b x y
  ... | no _ = nothing
  handle _ d r _ = nothing

  pairing : ℕ → Tree → Tree → Tree → Maybe Tree
  pairing d r a b with ev d r a
  ... | nothing = nothing
  ... | just x with ev d r b
  ...   | nothing = nothing
  ...   | just y = just (x ∙ y)

  closing : ℕ → Tree → Tree → Tree → Maybe Tree
  closing d r a b with ev d r a
  ... | nothing = nothing
  ... | just x = just (Clo x b)

  applying : ℕ → Tree → Tree → Tree → Maybe Tree
  applying zero r f a = nothing
  applying (suc d) r f a with ev d r f
  ... | nothing = nothing
  ... | just g with closure g
  ...   | nothing = nothing
  ...   | just (s , b) with ev d r a
  ...     | nothing = nothing
  ...     | just w = ev d (w ∙ s) b

  letting : ℕ → Tree → Tree → Tree → Maybe Tree
  letting d r a b with ev d r a
  ... | nothing = nothing
  ... | just u = ev d (u ∙ r) b

  splitting : ℕ → Tree → Tree → Tree → Tree → Maybe Tree
  splitting d r s a b with ev d r s
  ... | nothing = nothing
  ... | just (x ∙ y) = ev d (x ∙ y ∙ r) a
  ... | just (atom _) = ev d r b

  comparing : ℕ → Tree → Tree → Tree → Tree → Tree → Maybe Tree
  comparing d r a b x y with ev d r a
  ... | nothing = nothing
  ... | just u with ev d r b
  ...   | nothing = nothing
  ...   | just w with u ≟ᵗʳᵉᵉ w
  ...     | yes _ = ev d r x
  ...     | no _ = ev d r y

private
  fetch-sound : ∀ r n → fetch r n ≡ just v → Evalᵣ k r (CVar n) v
  fetch-sound (u ∙ r) n eq with n ≟ᵗʳᵉᵉ Zero
  fetch-sound (u ∙ r) .Zero refl | yes refl = var-here
  fetch-sound (u ∙ r) (h ∙ n) eq | no _ with h ≟ᵗʳᵉᵉ atom "S"
  ... | yes refl = var-there (fetch-sound r n eq)

  closure-sound : ∀ g {s b} → closure g ≡ just (s , b) → g ≡ Clo s b
  closure-sound (h ∙ t) eq with h ≟ᵗʳᵉᵉ atom "Clo"
  closure-sound (h ∙ (s ∙ b ∙ t)) eq | yes refl with t ≟ᵗʳᵉᵉ Nil
  closure-sound (h ∙ (s ∙ b ∙ t)) refl | yes refl | yes refl = refl

-- What it gives is an evaluation at the depth.
mutual
  sound : ∀ d r c → ev d r c ≡ just v → Evalᵣ (numeral d) r c v
  sound d r (h ∙ t) eq with tag h in found
  ... | just τ with named h τ found
  ...   | refl = handle-sound τ d r t eq

  handle-sound : ∀ τ d r t → handle τ d r t ≡ just v → Evalᵣ (numeral d) r (atom (name τ) ∙ t) v
  handle-sound tVar d r (n ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = fetch-sound r n eq
  handle-sound tQuote d r (w ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  handle-sound tQuote d r (w ∙ t) refl | yes refl = quote′
  handle-sound tPair d r (a ∙ b ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = pairing-sound d r a b eq
  handle-sound tLam d r (a ∙ b ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = closing-sound d r a b eq
  handle-sound tApp d r (f ∙ a ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = applying-sound d r f a eq
  handle-sound tLet d r (a ∙ b ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = letting-sound d r a b eq
  handle-sound tSplit d r (s ∙ a ∙ b ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = splitting-sound d r s a b eq
  handle-sound tEq d r (a ∙ b ∙ x ∙ y ∙ t) eq with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = comparing-sound d r a b x y eq

  pairing-sound : ∀ d r a b → pairing d r a b ≡ just v → Evalᵣ (numeral d) r (CPair a b) v
  pairing-sound d r a b eq with ev d r a in ea
  ... | just x with ev d r b in eb
  pairing-sound d r a b refl | just x | just y = pair (sound d r a ea) (sound d r b eb)

  closing-sound : ∀ d r a b → closing d r a b ≡ just v → Evalᵣ (numeral d) r (CLam a b) v
  closing-sound d r a b eq with ev d r a in ea
  closing-sound d r a b refl | just x = lam (sound d r a ea)

  applying-sound : ∀ d r f a → applying d r f a ≡ just v → Evalᵣ (numeral d) r (CApp f a) v
  applying-sound (suc d) r f a eq with ev d r f in ef
  ... | just g with closure g in eg
  ...   | just (s , b) with ev d r a in ea | closure-sound g eg
  ...     | just w | refl = app (sound d r f ef) (sound d r a ea) (sound d (w ∙ s) b eq)

  letting-sound : ∀ d r a b → letting d r a b ≡ just v → Evalᵣ (numeral d) r (CLet a b) v
  letting-sound d r a b eq with ev d r a in ea
  ... | just u = let′ (sound d r a ea) (sound d (u ∙ r) b eq)

  splitting-sound : ∀ d r s a b → splitting d r s a b ≡ just v → Evalᵣ (numeral d) r (CSplit s a b) v
  splitting-sound d r s a b eq with ev d r s in es
  ... | just (x ∙ y) = split-pair (sound d r s es) (sound d (x ∙ y ∙ r) a eq)
  ... | just (atom _) = split-atom (sound d r s es) (λ _ _ ()) (sound d r b eq)

  comparing-sound : ∀ d r a b x y → comparing d r a b x y ≡ just v →
    Evalᵣ (numeral d) r (CEq a b x y) v
  comparing-sound d r a b x y eq with ev d r a in ea
  ... | just u with ev d r b in eb
  ...   | just w with u ≟ᵗʳᵉᵉ w
  ...     | yes refl = eq-same (sound d r a ea) (sound d r b eb) (sound d r x eq)
  ...     | no differ = eq-different (sound d r a ea) (sound d r b eb) differ (sound d r y eq)

-- Every evaluation at a depth is what it gives.
complete : ∀ {k r c v} → Evalᵣ k r c v → ∀ d → k ≡ numeral d → ev d r c ≡ just v
complete var-here d _ = refl
complete (var-there p) d same = complete p d same
complete quote′ d _ = refl
complete (pair p q) d same rewrite complete p d same | complete q d same = refl
complete (lam p) d same rewrite complete p d same = refl
complete (app p q w) zero ()
complete (app p q w) (suc d) refl rewrite complete p d refl | complete q d refl = complete w d refl
complete (let′ p q) d same rewrite complete p d same = complete q d same
complete (split-pair p q) d same rewrite complete p d same = complete q d same
complete (split-atom {u = atom _} p _ q) d same rewrite complete p d same = complete q d same
complete (split-atom {u = _ ∙ _} p atomic q) d same = ⊥-elim (atomic _ _ refl)
complete (eq-same {x = x} p q w) d same rewrite complete p d same | complete q d same
  with x ≟ᵗʳᵉᵉ x
... | yes _ = complete w d same
... | no differ = ⊥-elim (differ refl)
complete (eq-different {x = x} {y = y} p q differ w) d same
  rewrite complete p d same | complete q d same with x ≟ᵗʳᵉᵉ y
... | yes equal = ⊥-elim (differ equal)
... | no _ = complete w d same

evaluates : Evalᵣ k r c v → ∃ λ d → ev d r c ≡ just v
evaluates {k} p = depth k , complete (numeric-run p) (depth k) refl
