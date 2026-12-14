{-# OPTIONS --safe #-}

-- The reverse translation as a PX program. A family of opens is a PX
-- program u: u applied to [k, q, i] gives a basis index of the open U_{k,q}.
-- The test `backward u` is a PX program: on [e, n] it reads n as a rank q,
-- an input i, a depth d and a stage t, runs u on [|e|, q, i] within depth d,
-- and returns q when that basis index is among those e enumerates by stage
-- t. It reports exactly the ranks the test read off the family reports.
module Shared.Difference.Omega.PX.Backward where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
import Shared.Difference.Omega.Programs as P
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Shared.Difference.Omega.Numbering using (module Numbering)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator using (ev; sound; evaluates)
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; interprets; case; none)
open import Shared.Difference.Omega.PX.Stages
open import Shared.Difference.Omega.PX.Codes
open import Shared.Difference.Omega.PX.Numbering using (numbering; reportᶜ)
  renaming (histories to same-history)
open import Shared.Difference.Omega.Classes numbering using (Opens; Represents; Reports; demands)
open import Shared.Difference.Omega.Reverse numbering using (probe; check; accept; accepted)
open import Shared.Difference.Omega.Effective numbering using (Effective)

open Numbering numbering using (Test)

opaque
  adder : Tree
  adder = program
    (split (V "arg") "self" "mn"
      (split (V "mn") "m" "n"
        (split (V "m") "_" "m′"
          (K (atom "S") ⊗ (V "self" ⋆ (V "self" ⊗ (V "m′" ⊗ V "n"))))
          (V "n"))
        (K Nil))
      (K Nil))

  adds : ∀ m n → Gives adder (adder ∙ numeral m ∙ numeral n) (numeral (m + n))
  adds zero n = gives (computed refl)
  adds (suc m) n =
    gives $ step refl $ step refl $ step refl $ pairᵉ quoteᵉ (invoke refl refl (adds m n))

opaque
  sizer : Tree
  sizer = program
    (split (V "arg") "self" "t"
      (split (V "t") "x" "y"
        (K (atom "S") ⊗
          (K adder ⋆ (K adder ⊗ ((V "self" ⋆ (V "self" ⊗ V "x")) ⊗ (V "self" ⋆ (V "self" ⊗ V "y"))))))
        (K Zero))
      (K Nil))

  sizes : ∀ t → Gives sizer (sizer ∙ t) (numeral (size t))
  sizes (atom _) = gives (computed refl)
  sizes (x ∙ y) = gives $ step refl $ step refl $ pairᵉ quoteᵉ $
    callᵉ (computed refl) (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (sizes x)) (invoke refl refl (sizes y))))
      (adds _ _)

isIn : Tree → Tree → Bool
isIn v (x ∙ rest) with v ≟ᵗʳᵉᵉ x
... | yes _ = true
... | no _ = isIn v rest
isIn v (atom _) = false

isIn-sound : ∀ v xs → isIn v xs ≡ true → v ∈ elements xs
isIn-sound v (x ∙ rest) eq with v ≟ᵗʳᵉᵉ x
... | yes refl = here refl
... | no _ = there (isIn-sound v rest eq)

isIn-complete : ∀ v xs → v ∈ elements xs → isIn v xs ≡ true
isIn-complete v (x ∙ rest) mem with v ≟ᵗʳᵉᵉ x
... | yes _ = refl
isIn-complete v (x ∙ rest) (here refl) | no ne = ⊥-elim (ne refl)
isIn-complete v (x ∙ rest) (there mem) | no _ = isIn-complete v rest mem

opaque
  finder : Tree
  finder = program
    (split (V "arg") "self" "vxs"
      (split (V "vxs") "v" "xs"
        (split (V "xs") "x" "rest"
          (same (V "v") (V "x") (K (atom "True")) (V "self" ⋆ (V "self" ⊗ (V "v" ⊗ V "rest"))))
          (K (atom "False")))
        (K Nil))
      (K Nil))

  finds : ∀ v xs → Gives finder (finder ∙ v ∙ xs) (truth (isIn v xs))
  finds v (atom _) = gives (computed refl)
  finds v (x ∙ rest) with v ≟ᵗʳᵉᵉ x
  ... | yes refl = gives $ step refl $ step refl $ step refl $ sameᵉ (computed refl) (computed refl) quoteᵉ
  ... | no differ = gives $ step refl $ step refl $ step refl $
    otherᵉ (computed refl) (computed refl) differ (invoke refl refl (finds v rest))

-- In scope: the input [e, n] and the family's code u.
probing : Px
probing =
  split (V "arg") "e" "rest"
    (split (V "rest") "n" "_"
      (bind "k" (K sizer ⋆ (K sizer ⊗ V "e"))
        (bind "xy" (K unpairer ⋆ (K unpairer ⊗ V "n")) (split (V "xy") "x" "y"
          (bind "qi" (K unpairer ⋆ (K unpairer ⊗ V "x")) (split (V "qi") "q" "i"
            (bind "dt" (K unpairer ⋆ (K unpairer ⊗ V "y")) (split (V "dt") "d" "t"
              (bind "r" (interpret (V "d") (K Nil) (applying (V "u") (V "k" ⊗ (V "q" ⊗ (V "i" ⊗ K Nil)))))
                (split (V "r") "v" "_"
                  (bind "h" (K historian ⋆ (K historian ⊗ (V "e" ⊗ V "t")))
                    (same (K finder ⋆ (K finder ⊗ (V "v" ⊗ V "h"))) (K (atom "True")) (V "q") (K Nil)))
                  (K Nil)))
              (K Nil)))
            (K Nil)))
          (K Nil))))
      (K Nil))
    (K Nil)

opaque
  test : Tree
  test = compile ("arg" ∷ "u" ∷ []) probing

backward : Tree → Tree
backward u = Clo (u ∙ Nil) test

-- The map from the family's code to the test's code is itself a PX program.
backer : Tree
backer = program (K (atom "Clo") ⊗ ((V "arg" ⊗ K Nil) ⊗ (K test ⊗ K Nil)))

backing : ∀ u → Gives backer u (backward u)
backing u = gives (computed refl)

-- What the test returns.
query : Tree → ℕ → ℕ → Tree
query e q i = numeral (size e) ∙ numeral q ∙ numeral i ∙ Nil

outAt : Tree → Tree → ℕ × ℕ → ℕ × ℕ → Tree
outAt u e (q , i) (d , t) with ev d Nil (CApp (CQuote u) (CQuote (query e q i)))
... | nothing = Nil
... | just v = if isIn v (history e t) then numeral q else Nil

out : Tree → Tree → ℕ → Tree
out u e n = outAt u e (diagonal (proj₁ (diagonal n))) (diagonal (proj₂ (diagonal n)))

opaque
  unfolding test

  probes : ∀ u e n → Gives (backward u) (e ∙ numeral n ∙ Nil) (out u e n)
  probes u e n with diagonal n | unpairs n
  ... | x , y | xy with diagonal x | unpairs x
  ...   | q , i | qi with diagonal y | unpairs y
  ...     | d , t | dt with ev d Nil (CApp (CQuote u) (CQuote (query e q i)))
                          | interprets d Nil (CApp (CQuote u) (CQuote (query e q i)))
  ...       | nothing | r = gives $ step refl $ step refl $ letᵉ (invoke refl refl (sizes e)) $
    letᵉ (invoke refl refl xy) $ step refl $ letᵉ (invoke refl refl qi) $ step refl $
    letᵉ (invoke refl refl dt) $ step refl $ letᵉ (invoke refl refl r) (computed refl)
  ...       | just v | r with isIn v (history e t) | finds v (history e t)
  ...         | true | f = gives $ step refl $ step refl $ letᵉ (invoke refl refl (sizes e)) $
    letᵉ (invoke refl refl xy) $ step refl $ letᵉ (invoke refl refl qi) $ step refl $
    letᵉ (invoke refl refl dt) $ step refl $ letᵉ (invoke refl refl r) $ step refl $
    letᵉ (invoke refl refl (histories e t)) $ sameᵉ (invoke refl refl f) quoteᵉ (computed refl)
  ...         | false | f = gives $ step refl $ step refl $ letᵉ (invoke refl refl (sizes e)) $
    letᵉ (invoke refl refl xy) $ step refl $ letᵉ (invoke refl refl qi) $ step refl $
    letᵉ (invoke refl refl dt) $ step refl $ letᵉ (invoke refl refl r) $ step refl $
    letᵉ (invoke refl refl (histories e t)) $ otherᵉ (invoke refl refl f) quoteᵉ (λ ()) quoteᵉ

-- The test reports q exactly when the family, run on [|e|, q, i] within
-- some depth, gives a basis index that e enumerates by some stage.
Found : Tree → Tree → ℕ → Set
Found u e q = ∃ λ i → ∃ λ d → ∃ λ t → ∃ λ v →
  ev d Nil (CApp (CQuote u) (CQuote (query e q i))) ≡ just v × v ∈ Read.history e t

number-numeral : ∀ q → number (numeral q) ≡ just q
number-numeral zero = refl
number-numeral (suc q) rewrite number-numeral q = refl

private
  found-at : ∀ u e q q′ i d t → number (outAt u e (q′ , i) (d , t)) ≡ just q → Found u e q
  found-at u e q q′ i d t eq with ev d Nil (CApp (CQuote u) (CQuote (query e q′ i))) in ran | eq
  ... | nothing | ()
  ... | just v | eq′ with isIn v (history e t) in inside | eq′
  ...   | false | ()
  ...   | true | eq″ with trans (sym (number-numeral q′)) eq″
  ...     | refl = i , d , t , v , ran ,
    subst (v ∈_) (elements-history e t) (isIn-sound v (history e t) inside)

  answers : ∀ u e q i d t v → ev d Nil (CApp (CQuote u) (CQuote (query e q i))) ≡ just v →
    v ∈ Read.history e t → outAt u e (q , i) (d , t) ≡ numeral q
  answers u e q i d t v ran mem
    rewrite ran | isIn-complete v (history e t) (subst (v ∈_) (sym (elements-history e t)) mem) = refl

  tested : ∀ u e q n d → answer (ev d Nil (CApp (CQuote (backward u)) (CQuote (e ∙ numeral n ∙ Nil)))) ≡ just q →
    Found u e q
  tested u e q n d eq with ev d Nil (CApp (CQuote (backward u)) (CQuote (e ∙ numeral n ∙ Nil))) in ran | eq
  ... | just w | eq′ with unique (numeral d , sound d Nil _ ran) (probes u e n)
  ...   | refl = found-at u e q (proj₁ x) (proj₂ x) (proj₁ y) (proj₂ y) eq′
    where
      x = diagonal (proj₁ (diagonal n))
      y = diagonal (proj₂ (diagonal n))

  reported : ∀ u e q → Found u e q → ∃ λ s → report (backward u) e s ≡ just q
  reported u e q (i , d , t , v , ran , mem) with reached q i | reached d t
  ... | x , ex | y , ey with reached x y
  ...   | n , en with probes u e n
  ...     | _ , run′ with evaluates run′
  ...       | d′ , value with reached n d′
  ...         | s , es = s ,
    trans (cong (reportAt (backward u) e) es) (trans (cong answer value)
      (trans (cong number outs) (number-numeral q)))
    where
      outs : out u e n ≡ numeral q
      outs = trans (cong (λ m → outAt u e (diagonal (proj₁ m)) (diagonal (proj₂ m))) en)
        (trans (cong₂ (outAt u e) ex ey) (answers u e q i d t v ran mem))

  -- The demand of a family at a stage, and back.
  demanded : ∀ (U : Opens) k z v → U k (P.nat (P.left z)) (P.right z) ≡ just v →
    demands U k z ≡ just (P.nat (P.left z) , v ∷ [])
  demanded U k z v eq with U k (P.nat (P.left z)) (P.right z) | eq
  ... | just _ | refl = refl

  undemanded : ∀ (U : Opens) k z q F → demands U k z ≡ just (q , F) →
    ∃ λ v → U k (P.nat (P.left z)) (P.right z) ≡ just v × q ≡ P.nat (P.left z) × F ≡ v ∷ []
  undemanded U k z q F eq with U k (P.nat (P.left z)) (P.right z) | eq
  ... | just v | refl = v , refl , refl , refl

opensAt : Tree → ℕ → ℕ → ℕ × ℕ → Maybe Tree
opensAt u k q (i , d) = ev d Nil (CApp (CQuote u) (CQuote (numeral k ∙ numeral q ∙ numeral i ∙ Nil)))

-- The family a code describes: at bound k and rank q, stage z runs the code
-- on [k, q, i] within depth d, where (i , d) is the z-th pair.
opens : Code → Opens
opens u k q z = opensAt (proj₁ u) k q (diagonal (P.nat z))

private
  probed : ∀ u e q → Found (proj₁ u) (proj₁ e) q → Reports (probe (demands (opens u))) e q
  probed u e q (i , d , t , v , ran , mem) with reached i d
  ... | s₁ , at = z , trans (cong (λ m → check m xs) demand)
      (trans (accept (P.nat (P.num q)) (v ∷ []) xs λ { _ (here refl) → inside })
        (cong just (P.decode q)))
    where
      z = (P.num q P.· P.num s₁) P.· P.num t
      xs = Numbering.history numbering e (P.nat (P.num t))
      opened : opens u (len e) (P.nat (P.num q)) (P.num s₁) ≡ just v
      opened rewrite P.decode q | P.decode s₁ | at = ran
      demand : demands (opens u) (len e) (P.num q P.· P.num s₁) ≡ just (P.nat (P.num q) , v ∷ [])
      demand = demanded (opens u) (len e) (P.num q P.· P.num s₁) v opened
      inside : v ∈ xs
      inside rewrite P.decode t = subst (v ∈_) (sym (same-history e t)) mem

  unprobed : ∀ u e q → Reports (probe (demands (opens u))) e q → Found (proj₁ u) (proj₁ e) q
  unprobed u e q (z , eq)
    with accepted (demands (opens u) (len e) (P.left z)) (Numbering.history numbering e (P.nat (P.right z))) q eq
  ... | F , demand , contained with undemanded (opens u) (len e) (P.left z) q F demand
  ...   | v , opened , refl , refl =
    proj₁ (diagonal (P.nat (P.right (P.left z)))) , proj₂ (diagonal (P.nat (P.right (P.left z)))) ,
    P.nat (P.right z) , v , opened ,
    subst (v ∈_) (same-history e (P.nat (P.right z))) (contained v (here refl))

opaque
  unfolding test sizer adder finder unpairer historian appender stager interpreter case none

  small-backward : ∀ {u} → Small u → Small (backward u)
  small-backward su = _ , ((su , _) , (toWitness {a? = small? test} _ , _))

backwardᶜ : Code → Code
backwardᶜ u = backward (proj₁ u) , small-backward {proj₁ u} (proj₂ u)

-- The test computed from a family's code represents the test read off the family.
backs : ∀ u → Represents (backwardᶜ u) (probe (demands (opens u)))
backs u e q =
  (λ { (s , hit) → probed u e q (tested (proj₁ u) (proj₁ e) q
    (proj₁ (diagonal s)) (proj₂ (diagonal s)) hit) }) ,
  (λ hit → reported (proj₁ u) (proj₁ e) q (unprobed u e q hit))

effective : Effective
effective = record { opens = opens ; backward = backwardᶜ ; backs = backs }
