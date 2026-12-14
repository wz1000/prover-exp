{-# OPTIONS --safe #-}

-- PX programs read as enumerations and as index tests, stage by stage, and
-- PX programs that compute those stages.
--
-- Stage s runs a program on one input within one depth of applications,
-- the pair (input , depth) being the s-th of the diagonal enumeration. A
-- name e enumerates every member of a list it returns for a numeral; a test
-- p reports the numeral it returns for the list [e, i].
module Shared.Difference.Omega.PX.Stages where

open import Data.Bool using (Bool; true; false; if_then_else_)
import Data.Fin as Fin
open import Data.Fin.Properties using (fromℕ<-cong)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<?_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Relation.Nullary using (yes; no; does)

open import Shared.Kernel.Syntax
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Difference.Omega.Numbering using (module Stages)
open import Shared.Difference.Omega.Programs using (diagonal; better; select)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator using (ev)
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; interprets)

-- The value of f applied to x, within depth d.
run : ℕ → Tree → Tree → Maybe Tree
run d f x = ev d Nil (CApp (CQuote f) (CQuote x))

elements : Tree → List Tree
elements (x ∙ xs) = x ∷ elements xs
elements (atom _) = []

batch : Maybe Tree → Tree
batch nothing = Nil
batch (just xs) = xs

stageAt : Tree → ℕ × ℕ → Tree
stageAt e (i , d) = batch (run d e (numeral i))

stage : Tree → ℕ → List Tree
stage e s = elements (stageAt e (diagonal s))

number : Tree → Maybe ℕ
number t with t ≟ᵗʳᵉᵉ Zero
number t | yes _ = just zero
number (atom _) | no _ = nothing
number (h ∙ t) | no _ with h ≟ᵗʳᵉᵉ atom "S"
... | no _ = nothing
... | yes _ with number t
...   | nothing = nothing
...   | just q = just (suc q)

number-numeral : ∀ q → number (numeral q) ≡ just q
number-numeral zero = refl
number-numeral (suc q) rewrite number-numeral q = refl

number-sound : ∀ v {q} → number v ≡ just q → v ≡ numeral q
number-sound v eq with v ≟ᵗʳᵉᵉ Zero
number-sound v refl | yes refl = refl
number-sound (h ∙ t) eq | no _ with h ≟ᵗʳᵉᵉ atom "S"
... | yes refl with number t in found
number-sound (h ∙ t) refl | no _ | yes refl | just q = cong (atom "S" ∙_) (number-sound t found)

answer : Maybe Tree → Maybe ℕ
answer nothing = nothing
answer (just v) = number v

reportAt : Tree → Tree → ℕ × ℕ → Maybe ℕ
reportAt p e (i , d) = answer (run d p (e ∙ numeral i ∙ Nil))

report : Tree → Tree → ℕ → Maybe ℕ
report p e s = reportAt p e (diagonal s)

module Read = Stages {Tree} {Tree} stage report

truth : Bool → Tree
truth true = atom "True"
truth false = atom "False"

rank : Maybe ℕ → Tree
rank nothing = Nil
rank (just q) = numeral q ∙ Nil

append : Tree → Tree → Tree
append (x ∙ xs) ys = x ∙ append xs ys
append (atom _) ys = ys

elements-append : ∀ xs ys → elements (append xs ys) ≡ elements xs ++ elements ys
elements-append (x ∙ xs) ys = cong (x ∷_) (elements-append xs ys)
elements-append (atom _) ys = refl

history : Tree → ℕ → Tree
history c zero = Nil
history c (suc n) = append (stageAt c (diagonal n)) (history c n)

elements-history : ∀ c n → elements (history c n) ≡ Read.history c n
elements-history c zero = refl
elements-history c (suc n) =
  trans (elements-append (stageAt c (diagonal n)) (history c n))
    (cong (stage c n ++_) (elements-history c n))

even : ℕ → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

private
  by : {A : Set} → Fin.Fin 2 → A → A → A
  by Fin.zero i j = i
  by (Fin.suc _) i j = j

  through : ∀ {A : Set} r (a i j : A) → select (just r) a i j ≡ by (r mod 2) i j
  through r a i j with r mod 2
  ... | Fin.zero = refl
  ... | Fin.suc _ = refl

  parity : ∀ r → r mod 2 ≡ (if even r then Fin.zero else Fin.suc Fin.zero)
  parity zero = refl
  parity (suc zero) = refl
  parity (suc (suc k)) = trans (fromℕ<-cong _ _ refl _ _) (parity k)

chosen : ∀ {A : Set} r (a i j : A) → select (just r) a i j ≡ (if even r then i else j)
chosen r a i j rewrite through r a i j | parity r with even r
... | true = refl
... | false = refl

-- The programs, each opaque outside the proof of what it gives.

opaque
  unpairer : Tree
  unpairer = program
    (split (V "arg") "self" "s"
      (split (V "s") "_" "s′"
        (bind "ij" (V "self" ⋆ (V "self" ⊗ V "s′"))
          (split (V "ij") "i" "j"
            (split (V "i") "_" "i′"
              (V "i′" ⊗ (K (atom "S") ⊗ V "j"))
              ((K (atom "S") ⊗ V "j") ⊗ K Zero))
            (K Nil)))
        (K Zero ⊗ K Zero))
      (K Nil))

  unpairs : ∀ s →
    Gives unpairer (unpairer ∙ numeral s) (numeral (proj₁ (diagonal s)) ∙ numeral (proj₂ (diagonal s)))
  unpairs zero = gives (computed refl)
  unpairs (suc s) with diagonal s | unpairs s
  ... | zero , j | p = gives $ step refl $ step refl $ letᵉ (invoke refl refl p) (computed refl)
  ... | suc i , j | p = gives $ step refl $ step refl $ letᵉ (invoke refl refl p) (computed refl)

opaque
  appender : Tree
  appender = program
    (split (V "arg") "self" "xy"
      (split (V "xy") "xs" "ys"
        (split (V "xs") "x" "rest"
          (V "x" ⊗ (V "self" ⋆ (V "self" ⊗ (V "rest" ⊗ V "ys"))))
          (V "ys"))
        (K Nil))
      (K Nil))

  appends : ∀ xs ys → Gives appender (appender ∙ xs ∙ ys) (append xs ys)
  appends (atom _) ys = gives (computed refl)
  appends (x ∙ xs) ys =
    gives $ step refl $ step refl $ step refl $ pairᵉ (computed refl) (invoke refl refl (appends xs ys))

-- The code that applies f to x, built as data.
applying : Px → Px → Px
applying f x =
  K (atom "App") ⊗ ((K (atom "Quote") ⊗ (f ⊗ K Nil)) ⊗ ((K (atom "Quote") ⊗ (x ⊗ K Nil)) ⊗ K Nil))

interpret : Px → Px → Px → Px
interpret d r c = K interpreter ⋆ (K interpreter ⊗ (d ⊗ (r ⊗ c)))

opaque
  stager : Tree
  stager = program
    (split (V "arg") "c" "s"
      (bind "id" (K unpairer ⋆ (K unpairer ⊗ V "s"))
        (split (V "id") "i" "d"
          (bind "r" (interpret (V "d") (K Nil) (applying (V "c") (V "i")))
            (split (V "r") "xs" "_" (V "xs") (K Nil)))
          (K Nil)))
      (K Nil))

  stages : ∀ c s → Gives stager (c ∙ numeral s) (stageAt c (diagonal s))
  stages c s with diagonal s | unpairs s
  ... | i , d | u with ev d Nil (CApp (CQuote c) (CQuote (numeral i)))
                     | interprets d Nil (CApp (CQuote c) (CQuote (numeral i)))
  ...   | nothing | p = gives $ step refl $ letᵉ (invoke refl refl u) $ step refl $
    letᵉ (invoke refl refl p) (computed refl)
  ...   | just xs | p = gives $ step refl $ letᵉ (invoke refl refl u) $ step refl $
    letᵉ (invoke refl refl p) (computed refl)

opaque
  historian : Tree
  historian = program
    (split (V "arg") "self" "cn"
      (split (V "cn") "c" "n"
        (split (V "n") "_" "m"
          (K appender ⋆ (K appender ⊗
            ((K stager ⋆ (V "c" ⊗ V "m")) ⊗ (V "self" ⋆ (V "self" ⊗ (V "c" ⊗ V "m"))))))
          (K Nil))
        (K Nil))
      (K Nil))

  histories : ∀ c n → Gives historian (historian ∙ c ∙ numeral n) (history c n)
  histories c zero = gives (computed refl)
  histories c (suc n) = gives $ step refl $ step refl $ step refl $
    callᵉ (computed refl) (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (stages c n))
      (invoke refl refl (histories c n)))) (appends _ _)

opaque
  reader : Tree
  reader = program
    (split (V "arg") "self" "v"
      (same (V "v") (K Zero) (K Zero ⊗ K Nil)
        (split (V "v") "h" "t"
          (same (V "h") (K (atom "S"))
            (bind "r" (V "self" ⋆ (V "self" ⊗ V "t"))
              (split (V "r") "q" "_" ((K (atom "S") ⊗ V "q") ⊗ K Nil) (K Nil)))
            (K Nil))
          (K Nil)))
      (K Nil))

  reads : ∀ v → Gives reader (reader ∙ v) (rank (number v))
  reads v with v ≟ᵗʳᵉᵉ Zero
  ... | yes refl = gives (computed refl)
  reads (atom _) | no differ = gives $ step refl $ otherᵉ (computed refl) quoteᵉ differ (computed refl)
  reads (h ∙ t) | no differ with h ≟ᵗʳᵉᵉ atom "S"
  ... | no other = gives $ step refl $ otherᵉ (computed refl) quoteᵉ differ $ step refl $
    otherᵉ (computed refl) quoteᵉ other quoteᵉ
  ... | yes refl with number t | reads t
  ...   | nothing | p = gives $ step refl $ otherᵉ (computed refl) quoteᵉ differ $ step refl $
    sameᵉ (computed refl) quoteᵉ $ letᵉ (invoke refl refl p) (computed refl)
  ...   | just q | p = gives $ step refl $ otherᵉ (computed refl) quoteᵉ differ $ step refl $
    sameᵉ (computed refl) quoteᵉ $ letᵉ (invoke refl refl p) (computed refl)

opaque
  reporter : Tree
  reporter = program
    (split (V "arg") "p" "es"
      (split (V "es") "e" "s"
        (bind "id" (K unpairer ⋆ (K unpairer ⊗ V "s"))
          (split (V "id") "i" "d"
            (bind "r" (interpret (V "d") (K Nil) (applying (V "p") (V "e" ⊗ (V "i" ⊗ K Nil))))
              (split (V "r") "v" "_" (K reader ⋆ (K reader ⊗ V "v")) (K Nil)))
            (K Nil)))
        (K Nil))
      (K Nil))

  reports : ∀ p e s → Gives reporter (p ∙ e ∙ numeral s) (rank (report p e s))
  reports p e s with diagonal s | unpairs s
  ... | i , d | u with ev d Nil (CApp (CQuote p) (CQuote (e ∙ numeral i ∙ Nil)))
                     | interprets d Nil (CApp (CQuote p) (CQuote (e ∙ numeral i ∙ Nil)))
  ...   | nothing | q = gives $ step refl $ step refl $ letᵉ (invoke refl refl u) $ step refl $
    letᵉ (invoke refl refl q) (computed refl)
  ...   | just v | q = gives $ step refl $ step refl $ letᵉ (invoke refl refl u) $ step refl $
    letᵉ (invoke refl refl q) $ step refl $ invoke refl refl (reads v)

opaque
  comparer : Tree
  comparer = program
    (split (V "arg") "self" "qr"
      (split (V "qr") "q" "r"
        (split (V "r") "_" "r′"
          (split (V "q") "_" "q′" (V "self" ⋆ (V "self" ⊗ (V "q′" ⊗ V "r′"))) (K (atom "True")))
          (K (atom "False")))
        (K Nil))
      (K Nil))

  compares : ∀ q r → Gives comparer (comparer ∙ numeral q ∙ numeral r) (truth (does (q <? r)))
  compares q zero = gives (computed refl)
  compares zero (suc r) = gives (computed refl)
  compares (suc q) (suc r) =
    gives $ step refl $ step refl $ step refl $ step refl $ invoke refl refl (compares q r)

opaque
  improver : Tree
  improver = program
    (split (V "arg") "old" "new"
      (split (V "new") "q" "_"
        (split (V "old") "r" "_"
          (same (K comparer ⋆ (K comparer ⊗ (V "q" ⊗ V "r"))) (K (atom "True")) (V "new") (V "old"))
          (V "new"))
        (V "old"))
      (K Nil))

  improves : ∀ old new → Gives improver (rank old ∙ rank new) (rank (better old new))
  improves old nothing = gives (computed refl)
  improves nothing (just q) = gives (computed refl)
  improves (just r) (just q) with q <? r in decided
  ... | yes _ = gives $ step refl $ step refl $ step refl $
    sameᵉ (invoke refl refl (answered decided)) quoteᵉ (computed refl)
    where
      answered : ∀ {d} → (q <? r) ≡ d → Gives comparer (comparer ∙ numeral q ∙ numeral r) (truth (does d))
      answered refl = compares q r
  ... | no _ = gives $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl (answered decided)) quoteᵉ (λ ()) (computed refl)
    where
      answered : ∀ {d} → (q <? r) ≡ d → Gives comparer (comparer ∙ numeral q ∙ numeral r) (truth (does d))
      answered refl = compares q r

opaque
  ranker : Tree
  ranker = program
    (split (V "arg") "self" "pen"
      (split (V "pen") "p" "en"
        (split (V "en") "e" "n"
          (split (V "n") "_" "m"
            (K improver ⋆ ((V "self" ⋆ (V "self" ⊗ (V "p" ⊗ (V "e" ⊗ V "m"))))
              ⊗ (K reporter ⋆ (V "p" ⊗ (V "e" ⊗ V "m")))))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  ranks : ∀ p e n → Gives ranker (ranker ∙ p ∙ e ∙ numeral n) (rank (Read.best p e n))
  ranks p e zero = gives (computed refl)
  ranks p e (suc n) = gives $ step refl $ step refl $ step refl $ step refl $
    callᵉ quoteᵉ (pairᵉ (invoke refl refl (ranks p e n)) (invoke refl refl (reports p e n)))
      (improves _ _)

opaque
  evener : Tree
  evener = program
    (split (V "arg") "self" "n"
      (split (V "n") "_" "m"
        (split (V "m") "_" "k" (V "self" ⋆ (V "self" ⊗ V "k")) (K (atom "False")))
        (K (atom "True")))
      (K Nil))

  evens : ∀ n → Gives evener (evener ∙ numeral n) (truth (even n))
  evens zero = gives (computed refl)
  evens (suc zero) = gives (computed refl)
  evens (suc (suc n)) = gives $ step refl $ step refl $ step refl $ invoke refl refl (evens n)

opaque
  selector : Tree
  selector = program
    (split (V "arg") "m" "aij"
      (split (V "aij") "a" "ij"
        (split (V "ij") "i" "j"
          (split (V "m") "r" "_"
            (same (K evener ⋆ (K evener ⊗ V "r")) (K (atom "True")) (V "i") (V "j"))
            (V "a"))
          (K Nil))
        (K Nil))
      (K Nil))

  selects : ∀ m a i j → Gives selector (rank m ∙ a ∙ i ∙ j) (select m a i j)
  selects nothing a i j = gives (computed refl)
  selects (just r) a i j rewrite chosen r a i j with even r | evens r
  ... | true | p = gives $ step refl $ step refl $ step refl $ step refl $
    sameᵉ (invoke refl refl p) quoteᵉ (computed refl)
  ... | false | p = gives $ step refl $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl p) quoteᵉ (λ ()) (computed refl)
