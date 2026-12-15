{-# OPTIONS --safe #-}

-- Tree programs that compare codes and give slots at every ordinal
-- 0 < α < ε₀ in its Cantor presentation (Epsilon). Tree programs recurse only
-- along the counter of a loop, so each recursion on terms is a machine run by
-- a loop for a number of steps the codes bound: a work list of pairs of codes
-- compared lexicographically, a work list of codes checked for normality, and
-- the exponents of a code checked against a. Every step keeps the value the
-- machine computes and lowers its measure until it stops, so the loop gives
-- that value, which EpsilonTerms proves is the decision of CnfBlock. Along the
-- stack the programs are those of CantorTrees. So at every level below ε₀ the
-- classes of Classes are related as at ω for tree programs, with no
-- hypothesis.
module Shared.Difference.Levels.EpsilonTrees where

open import Shared.Difference.Omega.Programs renaming (decode to natnum)
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Omega.Classes numbering using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Levels.Classes numbering using () renaming (module At to Level)
open import Shared.Difference.Levels.TreeSwitching using (Computed; bit; module Classes)
open import Shared.Difference.Levels.TreeOrders using (zeroBit; oneBit; less; lessNum)
open import Shared.Difference.Levels.CantorTrees using (colourT; colourL)
open import Shared.Ordinals.Cantor using
  (Cnf; 𝟎; ω^_+_; Normal; O; ⟨_∣_⟩; exp; compare; <ᶜ-irrefl; ≤ᶜ-<ᶜ; not<)
  renaming (less to lessᶜ; same to sameᶜ; more to moreᶜ)
open import Shared.Difference.Levels.CnfBlock using (_≟ᶜ_; dec; enc; dec-enc; diagBound; module Block)
open import Shared.Difference.Levels.EpsilonTerms
open import Shared.Difference.Levels.Epsilon
open import Data.Bool using (Bool; true; false; if_then_else_; not)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe using (just)
open import Data.Nat as ℕ using (ℕ; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; m≤m+n; m≤n+m; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst₂)
open import Relation.Nullary using (Dec; yes; no; does)
open +-*-Solver using (solve; _:+_; _:=_; con)

-- The term of a code, with enough fuel.
termAt : ℕ → Cnf
termAt c = dec (ℕ.suc c) c

private
  firstBelow : ∀ c → proj₁ (diagonal c) ≤ c
  firstBelow c = ≤-trans (m≤m+n _ _) (diagBound c)

  secondBelow : ∀ c → proj₂ (diagonal c) ≤ c
  secondBelow c = ≤-trans (m≤n+m _ (proj₁ (diagonal c))) (diagBound c)

fuelFree : ∀ f g c → c < f → c < g → dec f c ≡ dec g c
fuelFree ℕ.zero g c () _
fuelFree (ℕ.suc f) ℕ.zero c _ ()
fuelFree (ℕ.suc f) (ℕ.suc g) ℕ.zero _ _ = refl
fuelFree (ℕ.suc f) (ℕ.suc g) (ℕ.suc c) (s≤s cf) (s≤s cg) =
  cong₂ ω^_+_ (fuelFree f g _ (≤-<-trans (firstBelow c) cf) (≤-<-trans (firstBelow c) cg))
    (fuelFree f g _ (≤-<-trans (secondBelow c) cf) (≤-<-trans (secondBelow c) cg))

spread : ∀ c → termAt (ℕ.suc c) ≡ ω^ termAt (proj₁ (diagonal c)) + termAt (proj₂ (diagonal c))
spread c = cong₂ ω^_+_ (fuelFree (ℕ.suc c) _ _ (s≤s (firstBelow c)) ≤-refl)
  (fuelFree (ℕ.suc c) _ _ (s≤s (secondBelow c)) ≤-refl)

encoded : ∀ A → termAt (enc A) ≡ A
encoded A = dec-enc A (ℕ.suc (enc A)) ≤-refl

-- The code of the leading exponent.
expCode : ℕ → ℕ
expCode ℕ.zero = 0
expCode (ℕ.suc j) = proj₁ (diagonal j)

expAt : ∀ j → termAt (expCode j) ≡ exp (termAt j)
expAt ℕ.zero = refl
expAt (ℕ.suc j) = fuelFree _ (ℕ.suc j) _ ≤-refl (s≤s (firstBelow j))

-- A machine runs until it is done with a value; each step keeps the value it
-- computes and lowers its measure.
data Run (W : Set) : Set where
  going : W → Run W
  done : Bool → Run W

result : ∀ {W} → (W → Bool) → Run W → Bool
result v (going w) = v w
result v (done b) = b

measure : ∀ {W} → (W → ℕ) → Run W → ℕ
measure s (going w) = ℕ.suc (s w)
measure s (done _) = 0

proceed : ∀ {W} → (W → Run W) → Run W → Run W
proceed f (going w) = f w
proceed f (done b) = done b

steps : ∀ {W} → (W → Run W) → ℕ → Run W → Run W
steps f ℕ.zero s = s
steps f (ℕ.suc k) s = proceed f (steps f k s)

resultIf : ∀ {W} (v : W → Bool) b (x y : Run W) → result v (if b then x else y) ≡ (if b then result v x else result v y)
resultIf v true x y = refl
resultIf v false x y = refl

record Machine (W : Set) : Set where
  field
    step : W → Run W
    value : W → Bool
    weight : W → ℕ
    keeps : ∀ w → result value (step w) ≡ value w
    falls : ∀ w → measure weight (step w) ≤ weight w

module Halting {W : Set} (M : Machine W) where
  open Machine M

  private
    shift : ∀ k s → steps step (ℕ.suc k) s ≡ steps step k (proceed step s)
    shift ℕ.zero s = refl
    shift (ℕ.suc k) s = cong (proceed step) (shift k s)

    stays : ∀ k b → steps step k (done b) ≡ done b
    stays ℕ.zero b = refl
    stays (ℕ.suc k) b = cong (proceed step) (stays k b)

  halts : ∀ k s → measure weight s ≤ k → steps step k s ≡ done (result value s)
  halts ℕ.zero (going w) ()
  halts ℕ.zero (done b) _ = refl
  halts (ℕ.suc k) (done b) _ = stays (ℕ.suc k) b
  halts (ℕ.suc k) (going w) (s≤s le) =
    trans (shift k (going w)) (trans (halts k (step w) (≤-trans (falls w) le)) (cong done (keeps w)))

private
  shape : ∀ i j r → ℕ.suc (ℕ.suc (i ℕ.+ i) ℕ.+ (ℕ.suc (j ℕ.+ j) ℕ.+ r)) ≡ (3 ℕ.+ ((i ℕ.+ j) ℕ.+ (i ℕ.+ j))) ℕ.+ r
  shape = solve 3 (λ i j r → con 1 :+ ((con 1 :+ (i :+ i)) :+ ((con 1 :+ (j :+ j)) :+ r))
    := (con 3 :+ ((i :+ j) :+ (i :+ j))) :+ r) refl

  shape′ : ∀ c r → ℕ.suc (ℕ.suc c ℕ.+ ℕ.suc c) ℕ.+ r ≡ (3 ℕ.+ (c ℕ.+ c)) ℕ.+ r
  shape′ = solve 2 (λ c r → (con 1 :+ ((con 1 :+ c) :+ (con 1 :+ c))) :+ r := (con 3 :+ (c :+ c)) :+ r) refl

  -- Splitting a code c + 1 into codes i and j with i + j ≤ c lowers the weight.
  grow : ∀ i j c r → i ℕ.+ j ≤ c →
    ℕ.suc (ℕ.suc (i ℕ.+ i) ℕ.+ (ℕ.suc (j ℕ.+ j) ℕ.+ r)) ≤ ℕ.suc (ℕ.suc c ℕ.+ ℕ.suc c) ℕ.+ r
  grow i j c r le = subst₂ _≤_ (sym (shape i j r)) (sym (shape′ c r))
    (+-monoˡ-≤ r (+-monoʳ-≤ 3 (+-mono-≤ le le)))

  tailOf : ∀ {a b c d} → ω^ a + b ≡ ω^ c + d → b ≡ d
  tailOf refl = refl

  tailEq : ∀ a b d → does ((ω^ a + b) ≟ᶜ (ω^ a + d)) ≡ does (b ≟ᶜ d)
  tailEq a b d with b ≟ᶜ d | (ω^ a + b) ≟ᶜ (ω^ a + d)
  ... | yes refl | yes _ = refl
  ... | yes refl | no ne = ⊥-elim (ne refl)
  ... | no ne | yes eq = ⊥-elim (ne (tailOf eq))
  ... | no _ | no _ = refl

  headNe : ∀ {a b c d} → a ≢ c → does ((ω^ a + b) ≟ᶜ (ω^ c + d)) ≡ false
  headNe {a} {b} {c} {d} ne with (ω^ a + b) ≟ᶜ (ω^ c + d)
  ... | yes refl = ⊥-elim (ne refl)
  ... | no _ = refl

-- Lexicographic order: x before y, or x is y and the rest decides.
lexᵇ : Cnf → Cnf → Bool → Bool
lexᵇ x y v = if lessᵇ x y then true else (if does (x ≟ᶜ y) then v else false)

lexNode : ∀ a b c d v → lexᵇ (ω^ a + b) (ω^ c + d) v ≡ lexᵇ a c (lexᵇ b d v)
lexNode a b c d v with lessᵇ a c
... | true = refl
... | false with a ≟ᶜ c
...   | yes refl = cong (λ e → if lessᵇ b d then true else (if e then v else false)) (tailEq a b d)
...   | no differ = cong (λ e → if e then v else false) (headNe differ)

lexFalse : ∀ x y → lexᵇ x y false ≡ lessᵇ x y
lexFalse x y with lessᵇ x y
... | true = refl
... | false with x ≟ᶜ y
...   | yes _ = refl
...   | no _ = refl

-- The order of the terms of two codes, on a work list of pairs of codes.
Pairs : Set
Pairs = List (ℕ × ℕ)

lessStep : Pairs → Run Pairs
lessStep [] = done false
lessStep ((ℕ.zero , ℕ.zero) ∷ w) = going w
lessStep ((ℕ.zero , ℕ.suc _) ∷ w) = done true
lessStep ((ℕ.suc _ , ℕ.zero) ∷ w) = done false
lessStep ((ℕ.suc c , ℕ.suc d) ∷ w) =
  going ((proj₁ (diagonal c) , proj₁ (diagonal d)) ∷ (proj₂ (diagonal c) , proj₂ (diagonal d)) ∷ w)

lessValue : Pairs → Bool
lessValue [] = false
lessValue ((c , d) ∷ w) = lexᵇ (termAt c) (termAt d) (lessValue w)

pairsWeight : Pairs → ℕ
pairsWeight [] = 0
pairsWeight ((c , _) ∷ w) = ℕ.suc (c ℕ.+ c) ℕ.+ pairsWeight w

lessMachine : Machine Pairs
lessMachine = record { step = lessStep ; value = lessValue ; weight = pairsWeight ; keeps = keeps ; falls = falls }
  where
    keeps : ∀ w → result lessValue (lessStep w) ≡ lessValue w
    keeps [] = refl
    keeps ((ℕ.zero , ℕ.zero) ∷ w) = refl
    keeps ((ℕ.zero , ℕ.suc _) ∷ w) = refl
    keeps ((ℕ.suc _ , ℕ.zero) ∷ w) = refl
    keeps ((ℕ.suc c , ℕ.suc d) ∷ w) = sym (trans (cong₂ (λ x y → lexᵇ x y (lessValue w)) (spread c) (spread d))
      (lexNode (termAt (proj₁ (diagonal c))) (termAt (proj₂ (diagonal c)))
        (termAt (proj₁ (diagonal d))) (termAt (proj₂ (diagonal d))) (lessValue w)))

    falls : ∀ w → measure pairsWeight (lessStep w) ≤ pairsWeight w
    falls [] = z≤n
    falls ((ℕ.zero , ℕ.zero) ∷ w) = ≤-refl
    falls ((ℕ.zero , ℕ.suc _) ∷ w) = z≤n
    falls ((ℕ.suc _ , ℕ.zero) ∷ w) = z≤n
    falls ((ℕ.suc c , ℕ.suc d) ∷ w) = grow (proj₁ (diagonal c)) (proj₂ (diagonal c)) c (pairsWeight w) (diagBound c)

-- Normality of the terms of codes, on a work list of codes.
leadsNot : ∀ b a → leadsᵇ b a ≡ not (lessᵇ a (exp b))
leadsNot b a with leadsᵇ b a in e₁ | lessᵇ a (exp b) in e₂
... | true | true = ⊥-elim (<ᶜ-irrefl (≤ᶜ-<ᶜ (leads-to b a e₁) (less-to a (exp b) e₂)))
... | true | false = refl
... | false | true = refl
... | false | false = ⊥-elim (false≢true (trans (sym e₁)
  (leads-from b a (not< (λ p → false≢true (trans (sym e₂) (less-from a (exp b) p)))))))

private
  boolNode : ∀ A B v → (if lessᵇ A (exp B) then false else (if normalᵇ A then (if normalᵇ B then v else false) else false))
    ≡ (if normalᵇ (ω^ A + B) then v else false)
  boolNode A B v rewrite leadsNot B A with lessᵇ A (exp B) | normalᵇ A | normalᵇ B
  ... | true | true | true = refl
  ... | true | true | false = refl
  ... | true | false | _ = refl
  ... | false | true | true = refl
  ... | false | true | false = refl
  ... | false | false | _ = refl

normalNode : ℕ → ℕ → List ℕ → Run (List ℕ)
normalNode i j w = if lessᵇ (termAt i) (termAt (expCode j)) then done false else going (i ∷ j ∷ w)

normalStep : List ℕ → Run (List ℕ)
normalStep [] = done true
normalStep (ℕ.zero ∷ w) = going w
normalStep (ℕ.suc c ∷ w) = normalNode (proj₁ (diagonal c)) (proj₂ (diagonal c)) w

normalValue : List ℕ → Bool
normalValue [] = true
normalValue (c ∷ w) = if normalᵇ (termAt c) then normalValue w else false

listWeight : List ℕ → ℕ
listWeight [] = 0
listWeight (c ∷ w) = ℕ.suc (c ℕ.+ c) ℕ.+ listWeight w

normalMachine : Machine (List ℕ)
normalMachine = record { step = normalStep ; value = normalValue ; weight = listWeight ; keeps = keeps ; falls = falls }
  where
    node : ∀ i j w → result normalValue (normalNode i j w) ≡ (if normalᵇ (ω^ termAt i + termAt j) then normalValue w else false)
    node i j w = trans (resultIf normalValue (lessᵇ (termAt i) (termAt (expCode j))) (done false) (going (i ∷ j ∷ w)))
      (trans (cong (λ E → if lessᵇ (termAt i) E then false else normalValue (i ∷ j ∷ w)) (expAt j))
        (boolNode (termAt i) (termAt j) (normalValue w)))

    keeps : ∀ w → result normalValue (normalStep w) ≡ normalValue w
    keeps [] = refl
    keeps (ℕ.zero ∷ w) = refl
    keeps (ℕ.suc c ∷ w) = trans (node (proj₁ (diagonal c)) (proj₂ (diagonal c)) w)
      (cong (λ t → if normalᵇ t then normalValue w else false) (sym (spread c)))

    nodeFalls : ∀ i j c w → i ℕ.+ j ≤ c → measure listWeight (normalNode i j w) ≤ ℕ.suc (ℕ.suc c ℕ.+ ℕ.suc c) ℕ.+ listWeight w
    nodeFalls i j c w le with lessᵇ (termAt i) (termAt (expCode j))
    ... | true = z≤n
    ... | false = grow i j c (listWeight w) le

    falls : ∀ w → measure listWeight (normalStep w) ≤ listWeight w
    falls [] = z≤n
    falls (ℕ.zero ∷ w) = ≤-refl
    falls (ℕ.suc c ∷ w) = nodeFalls (proj₁ (diagonal c)) (proj₂ (diagonal c)) c w (diagBound c)

-- The exponents of the term of a code in [1, A), along its last summands.
belowNode : Cnf → ℕ → ℕ → Run ℕ
belowNode A ℕ.zero j = done false
belowNode A (ℕ.suc i) j = if lessᵇ (termAt (ℕ.suc i)) A then going j else done false

belowStep : Cnf → ℕ → Run ℕ
belowStep A ℕ.zero = done true
belowStep A (ℕ.suc c) = belowNode A (proj₁ (diagonal c)) (proj₂ (diagonal c))

belowMachine : Cnf → Machine ℕ
belowMachine A = record { step = belowStep A ; value = value ; weight = λ c → c ; keeps = keeps ; falls = falls }
  where
    value : ℕ → Bool
    value c = belowᵇ A (termAt c)

    node : ∀ i j → result value (belowNode A i j) ≡ belowᵇ A (ω^ termAt i + termAt j)
    node ℕ.zero j = refl
    node (ℕ.suc i) j = resultIf value (lessᵇ (termAt (ℕ.suc i)) A) (going j) (done false)

    keeps : ∀ c → result value (belowStep A c) ≡ value c
    keeps ℕ.zero = refl
    keeps (ℕ.suc c) = trans (node (proj₁ (diagonal c)) (proj₂ (diagonal c))) (cong (belowᵇ A) (sym (spread c)))

    nodeFalls : ∀ i j c → j ≤ c → measure (λ c → c) (belowNode A i j) ≤ ℕ.suc c
    nodeFalls ℕ.zero j c _ = z≤n
    nodeFalls (ℕ.suc i) j c le with lessᵇ (termAt (ℕ.suc i)) A
    ... | true = s≤s le
    ... | false = z≤n

    falls : ∀ c → measure (λ c → c) (belowStep A c) ≤ c
    falls ℕ.zero = z≤n
    falls (ℕ.suc c) = nodeFalls (proj₁ (diagonal c)) (proj₂ (diagonal c)) c (secondBelow c)

-- Machines as tree programs. A bit is the number of the left half of a
-- nonempty tree; going w is ø paired with w, done b the bit b paired with ø.
bitᵇ : Bool → ℕ
bitᵇ false = 0
bitᵇ true = 1

bitT : Bool → Tree
bitT b = num (bitᵇ b) · ø

runT : ∀ {W} → (W → Tree) → Run W → Tree
runT wT (going w) = ø · wT w
runT wT (done b) = bitT b · ø

bitDoes : ∀ {P : Set} (d : Dec P) → bit d ≡ bitᵇ (does d)
bitDoes (yes _) = refl
bitDoes (no _) = refl

-- ø where t gives ø and ø · ø elsewhere, and a branch on it.
filled : Tree
filled = foldTree (const ø) (const (ø · ø))

ifEmpty : Tree → Tree → Tree → Tree
ifEmpty t a b = branch (filled ∘ t) (pair a (pair b b))

looped : ∀ {W} (f : W → Run W) (wT : W → Tree) (stepT : Tree) →
  (∀ s → run stepT (runT wT s) ≡ runT wT (proceed f s)) →
  ∀ s k → iterate (run ø) (run (stepT ∘ snd)) (runT wT s) k ≡ runT wT (steps f k s)
looped f wT stepT stepped s ℕ.zero = refl
looped f wT stepT stepped s (ℕ.suc k) =
  trans (cong (run stepT) (looped f wT stepT stepped s k)) (stepped (steps f k s))

-- The step program in a loop, from a start and a fuel computed from the input.
machineT : Tree → Tree → Tree → Tree
machineT stepT start fuel = fst ∘ loop ø (stepT ∘ snd) ∘ pair start fuel

runs : ∀ {W} (M : Machine W) (wT : W → Tree) (stepT : Tree) →
  (∀ s → run stepT (runT wT s) ≡ runT wT (proceed (Machine.step M) s)) →
  ∀ start fuel x s → run start x ≡ runT wT s → measure (Machine.weight M) s ≤ nat (run fuel x) →
  run (machineT stepT start fuel) x ≡ bitT (result (Machine.value M) s)
runs M wT stepT stepped start fuel x s started bound =
  trans (cong (λ t → left (iterate (run ø) (run (stepT ∘ snd)) t (nat (run fuel x)))) started)
    (trans (cong left (looped (Machine.step M) wT stepT stepped s (nat (run fuel x))))
      (cong (λ r → left (runT wT r)) (Halting.halts M _ s bound)))

-- A work list of the input alone; twice the number t gives, plus 2; one more than the input.
startT oneMore : Tree
startT = pair (const ø) (pair ø (const ø))
oneMore = pair (const ø) ø

fuelOf : Tree → Tree
fuelOf t = join t (join t (const (num 2)))

private
  natAppend : ∀ x y → nat (append x y) ≡ nat x ℕ.+ nat y
  natAppend x y = trans (cong length (items-append x y)) (length-++ (items x))

  doubled : ∀ c → ℕ.suc (ℕ.suc (c ℕ.+ c) ℕ.+ 0) ≡ c ℕ.+ (c ℕ.+ 2)
  doubled = solve 1 (λ c → con 1 :+ ((con 1 :+ (c :+ c)) :+ con 0) := c :+ (c :+ con 2)) refl

  fuelBound : ∀ c → ℕ.suc (ℕ.suc (c ℕ.+ c) ℕ.+ 0) ≤ nat (append (num c) (append (num c) (num 2)))
  fuelBound c = ≤-reflexive (trans (doubled c) (sym (trans (natAppend (num c) _)
    (cong₂ ℕ._+_ (natnum c) (trans (natAppend (num c) (num 2)) (cong (ℕ._+ 2) (natnum c)))))))

  andTrue : ∀ b → (if b then true else false) ≡ b
  andTrue true = refl
  andTrue false = refl

-- The order of terms of codes.
pairsT : Pairs → Tree
pairsT [] = ø
pairsT ((c , d) ∷ w) = (num c · num d) · pairsT w

private
  headC headD tailP splitC splitD : Tree
  headC = fst ∘ fst ∘ snd
  headD = snd ∘ fst ∘ snd
  tailP = snd ∘ snd
  splitC = diagonalPair ∘ snd ∘ headC
  splitD = diagonalPair ∘ snd ∘ headD

lessStepT : Tree
lessStepT = ifEmpty fst
  (ifEmpty snd (const (bitT false · ø))
    (ifEmpty headC
      (ifEmpty headD (pair (const ø) tailP) (const (bitT true · ø)))
      (ifEmpty headD (const (bitT false · ø))
        (pair (const ø)
          (pair (pair (fst ∘ splitC) (fst ∘ splitD)) (pair (pair (snd ∘ splitC) (snd ∘ splitD)) tailP))))))
  ø

lessStepped : ∀ s → run lessStepT (runT pairsT s) ≡ runT pairsT (proceed lessStep s)
lessStepped (done false) = refl
lessStepped (done true) = refl
lessStepped (going []) = refl
lessStepped (going ((ℕ.zero , ℕ.zero) ∷ w)) = refl
lessStepped (going ((ℕ.zero , ℕ.suc d) ∷ w)) = refl
lessStepped (going ((ℕ.suc c , ℕ.zero) ∷ w)) = refl
lessStepped (going ((ℕ.suc c , ℕ.suc d) ∷ w)) rewrite natnum c | natnum d = refl

opaque
  lessT : Tree
  lessT = machineT lessStepT startT (fuelOf fst)

  lessRuns : ∀ c d → run lessT (num c · num d) ≡ bitT (lessᵇ (termAt c) (termAt d))
  lessRuns c d = trans
    (runs lessMachine pairsT lessStepT lessStepped startT (fuelOf fst) (num c · num d) (going ((c , d) ∷ [])) refl (fuelBound c))
    (cong bitT (lexFalse (termAt c) (termAt d)))

-- Normality of the term of a code.
listT : List ℕ → Tree
listT [] = ø
listT (c ∷ w) = num c · listT w

opaque
  expT : Tree
  expT = ifEmpty ø (const ø) (fst ∘ diagonalPair ∘ snd)

  expRuns : ∀ j → run expT (num j) ≡ num (expCode j)
  expRuns ℕ.zero = refl
  expRuns (ℕ.suc j) rewrite natnum j = refl

private
  headN tailN splitN : Tree
  headN = fst ∘ snd
  tailN = snd ∘ snd
  splitN = diagonalPair ∘ snd ∘ headN

normalStepT : Tree
normalStepT = ifEmpty fst
  (ifEmpty snd (const (bitT true · ø))
    (ifEmpty headN (pair (const ø) tailN)
      (branch (lessT ∘ pair (fst ∘ splitN) (expT ∘ snd ∘ splitN))
        (pair (const (bitT false · ø))
          (pair (pair (const ø) (pair (fst ∘ splitN) (pair (snd ∘ splitN) tailN)))
            (const (bitT false · ø)))))))
  ø

normalStepped : ∀ s → run normalStepT (runT listT s) ≡ runT listT (proceed normalStep s)
normalStepped (done false) = refl
normalStepped (done true) = refl
normalStepped (going []) = refl
normalStepped (going (ℕ.zero ∷ w)) = refl
normalStepped (going (ℕ.suc c ∷ w))
  rewrite natnum c | expRuns (proj₂ (diagonal c)) | lessRuns (proj₁ (diagonal c)) (expCode (proj₂ (diagonal c)))
  with lessᵇ (termAt (proj₁ (diagonal c))) (termAt (expCode (proj₂ (diagonal c))))
... | true = refl
... | false = refl

opaque
  normalT : Tree
  normalT = machineT normalStepT startT (fuelOf ø)

  normalRuns : ∀ i → run normalT (num i) ≡ bitT (normalᵇ (termAt i))
  normalRuns i = trans
    (runs normalMachine listT normalStepT normalStepped startT (fuelOf ø) (num i) (going (i ∷ [])) refl (fuelBound i))
    (cong bitT (andTrue (normalᵇ (termAt i))))

-- The exponents of the term of a code in [1, A), A of code a.
private
  splitB : Tree
  splitB = diagonalPair ∘ snd ∘ snd

belowStepT : ℕ → Tree
belowStepT a = ifEmpty fst
  (ifEmpty snd (const (bitT true · ø))
    (ifEmpty (fst ∘ splitB) (const (bitT false · ø))
      (branch (lessT ∘ pair (fst ∘ splitB) (const (num a)))
        (pair (const (bitT false · ø))
          (pair (const (bitT false · ø)) (pair (const ø) (snd ∘ splitB)))))))
  ø

belowStepped : ∀ A s → run (belowStepT (enc A)) (runT num s) ≡ runT num (proceed (belowStep A) s)
belowStepped A (done false) = refl
belowStepped A (done true) = refl
belowStepped A (going ℕ.zero) = refl
belowStepped A (going (ℕ.suc c)) rewrite natnum c with diagonal c
... | ℕ.zero , j = refl
... | ℕ.suc i , j rewrite lessRuns (ℕ.suc i) (enc A) | encoded A with lessᵇ (termAt (ℕ.suc i)) A
...   | true = refl
...   | false = refl

opaque
  belowT : ℕ → Tree
  belowT a = machineT (belowStepT a) oneMore oneMore

  belowRuns : ∀ A c → run (belowT (enc A)) (num c) ≡ bitT (belowᵇ A (termAt c))
  belowRuns A c = runs (belowMachine A) num (belowStepT (enc A)) (belowStepped A) oneMore oneMore (num c) (going c) refl
    (≤-reflexive (cong ℕ.suc (sym (natnum c))))

-- The code of the limit part: the code itself if its term passes the checks, 0 otherwise.
limitCode : Cnf → ℕ → ℕ
limitCode A i = if normalᵇ (termAt i) then (if belowᵇ A (termAt i) then i else 0) else 0

limitTerm : ∀ A i → termAt (limitCode A i) ≡ checkᶜ A (termAt i)
limitTerm A i with normalᵇ (termAt i) | belowᵇ A (termAt i)
... | true | true = refl
... | true | false = refl
... | false | _ = refl

opaque
  limitT : ℕ → Tree
  limitT a = branch normalT (pair (const ø) (pair (const ø) (branch (belowT a) (pair (const ø) (pair (const ø) ø)))))

  limitRuns : ∀ A i → run (limitT (enc A)) (num i) ≡ num (limitCode A i)
  limitRuns A i rewrite normalRuns i | belowRuns A i with normalᵇ (termAt i) | belowᵇ A (termAt i)
  ... | true | true = refl
  ... | true | false = refl
  ... | false | _ = refl

-- The order of ranks of the block of ω^A: limit parts compared both ways, then finite parts.
blockStepT : ℕ → Tree
blockStepT a = branch (lessT ∘ pair L L′)
  (pair zeroBit (pair (branch (lessT ∘ pair L′ L) (pair zeroBit (pair (less ∘ pair (snd ∘ fst) (snd ∘ snd)) zeroBit)))
    oneBit))
  where
    L L′ : Tree
    L = limitT a ∘ fst ∘ fst
    L′ = limitT a ∘ fst ∘ snd

blockT : ℕ → Tree
blockT a = blockStepT a ∘ pair (diagonalPair ∘ fst) (diagonalPair ∘ snd)

private
  equalOf : ∀ x y → lessᵇ x y ≡ false → lessᵇ y x ≡ false → x ≡ y
  equalOf x y e₁ e₂ with compare x y
  ... | lessᶜ p = ⊥-elim (false≢true (trans (sym e₁) (less-from x y p)))
  ... | sameᶜ eq = eq
  ... | moreᶜ p = ⊥-elim (false≢true (trans (sym e₂) (less-from y x p)))

twice : ∀ x n y m → blockᵇ x n y m ≡ (if lessᵇ x y then true else (if lessᵇ y x then false else does (n ℕ.<? m)))
twice x n y m with lessᵇ x y in e₁ | lessᵇ y x in e₂ | x ≟ᶜ y
... | true | _ | _ = refl
... | false | true | yes refl = ⊥-elim (false≢true (trans (sym e₁) e₂))
... | false | true | no _ = refl
... | false | false | yes _ = refl
... | false | false | no differ = ⊥-elim (differ (equalOf x y e₁ e₂))

coreBlockT : ∀ a i n j m li lj → run (limitT a) (num i) ≡ num li → run (limitT a) (num j) ≡ num lj →
  read (run (blockStepT a) ((num i · num n) · (num j · num m))) ≡
  just (bitᵇ (if lessᵇ (termAt li) (termAt lj) then true else (if lessᵇ (termAt lj) (termAt li) then false else does (n ℕ.<? m))))
coreBlockT a i n j m li lj ei ej rewrite ei | ej | lessRuns li lj | lessRuns lj li
  with lessᵇ (termAt li) (termAt lj) | lessᵇ (termAt lj) (termAt li)
... | true | _ = refl
... | false | true = refl
... | false | false = trans (lessNum n m) (cong just (bitDoes (n ℕ.<? m)))

blockL : ∀ A x y →
  read (run (blockT (enc A)) (x · y)) ≡ just (bit (Block._⊏?_ A (Block.decode A (nat x)) (Block.decode A (nat y))))
blockL A x y = trans (coreBlockT (enc A) i n j m (limitCode A i) (limitCode A j) (limitRuns A i) (limitRuns A j))
  (cong just (trans (cong₂ (λ u v → bitᵇ (if lessᵇ u v then true else (if lessᵇ v u then false else does (n ℕ.<? m))))
      (limitTerm A i) (limitTerm A j))
    (trans (cong bitᵇ (sym (twice (checkᶜ A (termAt i)) n (checkᶜ A (termAt j)) m)))
      (trans (cong bitᵇ (Ranks.orders A (nat x) (nat y))) (sym (bitDoes _))))))
  where
    i = proj₁ (diagonal (nat x))
    n = proj₂ (diagonal (nat x))
    j = proj₁ (diagonal (nat y))
    m = proj₂ (diagonal (nat y))

-- Along the stack, as in CantorTrees.
cmpBlockT : O → Tree
cmpBlockT ⟨ 𝟎 ∣ _ ⟩ = zeroBit
cmpBlockT ⟨ ω^ a + b ∣ _ ⟩ = blockT (enc (ω^ a + b))

cmpBlockL : ∀ e {T} x y →
  read (run (cmpBlockT e) (x · y)) ≡ just (bit (_≺?_ {e ∷ T} (inj₂ (blockOf e (nat x))) (inj₂ (blockOf e (nat y)))))
cmpBlockL ⟨ 𝟎 ∣ _ ⟩ x y = refl
cmpBlockL ⟨ ω^ a + b ∣ _ ⟩ x y = blockL (ω^ a + b) x y

private
  halvesOf unpaired : Tree
  halvesOf = pair (snd ∘ fst) (snd ∘ snd)
  unpaired = pair (diagonalPair ∘ fst) (diagonalPair ∘ snd)

cmpStep : O → Tree → Tree
cmpStep e r = branch (fst ∘ fst)
  (pair (branch (fst ∘ snd) (pair (cmpBlockT e ∘ halvesOf) (pair zeroBit zeroBit)))
    (pair lower lower))
  where lower = branch (fst ∘ snd) (pair oneBit (pair (r ∘ halvesOf) (r ∘ halvesOf)))

cmpT : ∀ {T} → Stack T → Tree
cmpT (bottom e) = cmpBlockT e
cmpT (over e s) = cmpStep e (cmpT s) ∘ unpaired

mutual
  cmpL : ∀ {T} (st : Stack T) x y →
    read (run (cmpT st) (x · y)) ≡ just (bit (rankOf st (nat x) ≺? rankOf st (nat y)))
  cmpL (bottom e) x y = cmpBlockL e {[]} x y
  cmpL (over e s) x y =
    stepL e s (proj₁ (diagonal (nat x))) (proj₂ (diagonal (nat x))) (proj₁ (diagonal (nat y))) (proj₂ (diagonal (nat y)))

  stepL : ∀ e {e′ T} (s : Stack (e′ ∷ T)) i n j m →
    read (run (cmpStep e (cmpT s)) ((num i · num n) · (num j · num m))) ≡
      just (bit (choice e s (i , n) ≺? choice e s (j , m)))
  stepL e {e′} {T} s ℕ.zero n ℕ.zero m = trans (cmpBlockL e {e′ ∷ T} (num n) (num m))
    (cong₂ (λ a b → just (bit (_≺?_ {e ∷ e′ ∷ T} (inj₂ (blockOf e a)) (inj₂ (blockOf e b))))) (natnum n) (natnum m))
  stepL e s ℕ.zero n (ℕ.suc j) m = refl
  stepL e s (ℕ.suc i) n ℕ.zero m = refl
  stepL e s (ℕ.suc i) n (ℕ.suc j) m = trans (cmpL s (num n) (num m))
    (cong₂ (λ a b → just (bit (rankOf s a ≺? rankOf s b))) (natnum n) (natnum m))

-- Slots: 0 for a singleton, the parity of the finite part in a power block.
topSlotT : O → Tree
topSlotT ⟨ 𝟎 ∣ _ ⟩ = const ø
topSlotT ⟨ ω^ _ + _ ∣ _ ⟩ = colourT 1

private
  widened : ∀ {m} b → toℕ (widen {m} b) ≡ toℕ b
  widened zero = refl
  widened (suc zero) = refl

topSlotL : ∀ e {T} x → nat (run (topSlotT e) x) ≡ toℕ (slot {e ∷ T} (inj₂ (blockOf e (nat x))))
topSlotL ⟨ 𝟎 ∣ _ ⟩ x = refl
topSlotL ⟨ ω^ _ + _ ∣ _ ⟩ x = trans (colourL 1 x) (sym (widened _))

slotStep : O → Tree → Tree
slotStep e r = branch fst (pair (topSlotT e ∘ snd) (pair lower lower))
  where lower = pair (const ø) (pair (const ø) (r ∘ snd))

slotT : ∀ {T} → Stack T → Tree
slotT (bottom e) = topSlotT e
slotT (over e s) = slotStep e (slotT s) ∘ diagonalPair

mutual
  slotL : ∀ {T} (st : Stack T) x → nat (run (slotT st) x) ≡ toℕ (slot (rankOf st (nat x)))
  slotL (bottom e) x = topSlotL e {[]} x
  slotL (over e s) x = slotStepL e s (proj₁ (diagonal (nat x))) (proj₂ (diagonal (nat x)))

  slotStepL : ∀ e {e′ T} (s : Stack (e′ ∷ T)) i n →
    nat (run (slotStep e (slotT s)) (num i · num n)) ≡ toℕ (slot (choice e s (i , n)))
  slotStepL e {e′} {T} s ℕ.zero n = trans (topSlotL e {e′ ∷ T} (num n))
    (cong (λ c → toℕ (slot {e ∷ e′ ∷ T} (inj₂ (blockOf e c)))) (natnum n))
  slotStepL e s (ℕ.suc i) n = cong (λ k → ℕ.suc (ℕ.suc k))
    (trans (slotL s (num n)) (cong (λ c → toℕ (slot (rankOf s c))) (natnum n)))

-- Every 0 < α < ε₀ in its Cantor presentation is computed by tree programs.
computed : ∀ {a b} (n : Normal (ω^ a + b)) → Computed (presentation n) slot
computed n = record
  { rank = rankOf (stack n)
  ; decodes = λ _ → refl
  ; lt = cmpT (stack n)
  ; sl = slotT (stack n)
  ; compares = cmpL (stack n)
  ; slots = slotL (stack n)
  }

-- The classes of Classes at every 0 < α < ε₀, for tree programs.
module At {a b} (n : Normal (ω^ a + b)) = Classes (presentation n) (normal n) (computed n)

-- With excluded middle only to read the two-case form: the Markov class is
-- contained in the K class, the family computed from the test code alone, and
-- the K class in the class of index tests given by procedures.
module _ {a b} (n : Normal (ω^ a + b)) (S : Space) where
  open Level.Over (presentation n) S using (Markov; Procedure) renaming (K to Kᶜ)

  belowε₀ : Classical → ∀ A → (Markov A → Kᶜ A) × (Kᶜ A → Procedure A)
  belowε₀ = At.classes n S
