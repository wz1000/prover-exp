{-# OPTIONS --safe #-}

-- What "PX is an acceptable numbering" must mean for the theorem to pass to
-- another machine, such as the universal machine of M. Hoyrup and C. Rojas,
-- arXiv:1409.6977: translations of programs both ways that keep what the
-- programs compute, lengthen them by at most a constant (the invariance
-- theorem), and are computed by programs. From these alone, the Markov and
-- K classes of the other machine are those of PX, in the two-case form.
module Shared.Difference.Omega.PX.Transfer where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-monoʳ-≤; ≤-trans)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Evaluation.Evaluation using
  (app; quote′; var-here; let′; split-pair; split-atom) renaming (deterministic to one-value)
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes
open import Shared.Difference.Omega.PX.Backward using (adder; adds)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.Classes numbering using (Space; module Over)

private
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

-- A machine: programs applied to trees give trees; a length; programs as
-- data; one value per input; and running one program on what another gives.
record Machine : Set₁ where
  field
    Program : Set
    Runs : Program → Tree → Tree → Set
    length : Program → ℕ
    quoted : Program → Tree
    deterministic : ∀ {f x y y′} → Runs f x y → Runs f x y′ → y ≡ y′
    after : Program → Program → Program
    runs-after : ∀ p c x i y → Runs (after p c) (x ∙ numeral i ∙ Nil) y ↔
      (∃ λ x′ → Runs c x x′ × Runs p (x′ ∙ numeral i ∙ Nil) y)

-- The notions of the paper for a machine.
module Notions (M : Machine) where
  open Machine M

  -- f computes a Type-2 name of E.
  Computes : Program → (Tree → Set) → Set
  Computes f E = (∀ n → ∃ λ x → Runs f (numeral n) x × E x) × (∀ x → E x → ∃ λ n → Runs f (numeral n) x)

  -- K(E) ≤ k.
  Short : ℕ → (Tree → Set) → Set
  Short k E = ∃ λ f → length f ≤ k × Computes f E

  -- The index test p reports q for the program f.
  Tested : Program → Program → ℕ → Set
  Tested p f q = ∃ λ i → Runs p (quoted f ∙ numeral i ∙ Nil) (numeral q)

  -- The point E lies in the open of rank q at bound k of the family u.
  Hits : Program → ℕ → (Tree → Set) → ℕ → Set
  Hits u k E q = ∃ λ i → ∃ λ v → Runs u (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v × E v

  module On (S : Space) where
    open Space S
    open Over S using (Classification)

    Markov Kolmogorov : Classification → Set
    Markov A = ∃ λ p → ∀ x f → Computes f (E x) → Correct (Tested p f) (A x)
    Kolmogorov A = ∃ λ u → ∀ k x → Short k (E x) → Correct (Hits u k (E x)) (A x)

private
  transport : ∀ {H H′ : ℕ → Set} {t} → (∀ q → H q ↔ H′ q) → Correct H t → Correct H′ t
  transport alike (least , none) =
    (λ r hit minimal → least r (proj₂ (alike r) hit) (λ q found → minimal q (proj₁ (alike q) found))) ,
    (λ none′ → none (λ q found → none′ q (proj₁ (alike q) found)))

-- An application whose parts give a closure and an argument is a call of it.
called : ∀ {r f a g x w} → r ⊢ CApp f a ⇓ w → r ⊢ f ⇓ g → r ⊢ a ⇓ x → Gives g x w
called (_ , app pf pa body) (_ , qf) (_ , qa) with one-value pf qf | one-value pa qa
... | refl | refl = _ , app quote′ quote′ body

small-numeral : ∀ n → Small (numeral n)
small-numeral zero = _
small-numeral (suc n) = _ , small-numeral n

-- On [x, i], run p on [c x, i].
following-body : Tree
following-body = compile ("arg" ∷ "p" ∷ "c" ∷ [])
  (split (V "arg") "x" "rest" (bind "y" (V "c" ⋆ V "x") (V "p" ⋆ (V "y" ⊗ V "rest"))) (K Nil))

following : Tree → Tree → Tree
following p c = Clo (p ∙ c ∙ Nil) following-body

follows : ∀ p c x i y → Gives (following p c) (x ∙ numeral i ∙ Nil) y ↔
  (∃ λ x′ → Gives c x x′ × Gives p (x′ ∙ numeral i ∙ Nil) y)
follows p c x i y = to , from
  where
    to : Gives (following p c) (x ∙ numeral i ∙ Nil) y →
      ∃ λ x′ → Gives c x x′ × Gives p (x′ ∙ numeral i ∙ Nil) y
    to (_ , app quote′ quote′ (split-pair var-here (let′ dc dp))) =
      _ , called (_ , dc) (computed refl) (computed refl) , called (_ , dp) (computed refl) (computed refl)
    to (_ , app quote′ quote′ (split-atom var-here atomic _)) = ⊥-elim (atomic _ _ refl)

    from : (∃ λ x′ → Gives c x x′ × Gives p (x′ ∙ numeral i ∙ Nil) y) →
      Gives (following p c) (x ∙ numeral i ∙ Nil) y
    from (x′ , gc , gp) = gives $ step refl $
      letᵉ (callᵉ (computed refl) (computed refl) gc) (callᵉ (computed refl) (computed refl) gp)

small-following : ∀ {p c} → Small p → Small c → Small (following p c)
small-following sp sc = _ , ((sp , sc , _) , (toWitness {a? = small? following-body} _ , _))

-- On [k, q, i], run u on [c + k, q, i].
opaque
  unfolding adder

  shifting-body : Tree
  shifting-body = compile ("arg" ∷ "u" ∷ "c" ∷ [])
    (split (V "arg") "k" "rest"
      (bind "m" (K adder ⋆ (K adder ⊗ (V "c" ⊗ V "k"))) (V "u" ⋆ (V "m" ⊗ V "rest"))) (K Nil))

  shifting : ℕ → Tree → Tree
  shifting c u = Clo (u ∙ numeral c ∙ Nil) shifting-body

  shifts : ∀ c u k q i v → Gives (shifting c u) (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v ↔
    Gives u (numeral (c + k) ∙ numeral q ∙ numeral i ∙ Nil) v
  shifts c u k q i v = to , from
    where
      to : Gives (shifting c u) (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v →
        Gives u (numeral (c + k) ∙ numeral q ∙ numeral i ∙ Nil) v
      to (_ , app quote′ quote′ (split-pair var-here (let′ da du)))
        with unique (called (_ , da) quoteᵉ (computed refl)) (adds c k)
      ... | refl = called (_ , du) (computed refl) (computed refl)
      to (_ , app quote′ quote′ (split-atom var-here atomic _)) = ⊥-elim (atomic _ _ refl)

      from : Gives u (numeral (c + k) ∙ numeral q ∙ numeral i ∙ Nil) v →
        Gives (shifting c u) (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v
      from g = gives $ step refl $
        letᵉ (callᵉ quoteᵉ (computed refl) (adds c k)) (callᵉ (computed refl) (computed refl) g)

  small-shifting : ∀ c {u} → Small u → Small (shifting c u)
  small-shifting c su =
    _ , ((su , small-numeral c , _) , (toWitness {a? = small? shifting-body} _ , _))

shiftᶜ : ℕ → Code → Code
shiftᶜ c u = shifting c (proj₁ u) , small-shifting c {proj₁ u} (proj₂ u)

-- PX programs as a machine.
px : Machine
px = record
  { Program = Code
  ; Runs = λ g → Gives (proj₁ g)
  ; length = len
  ; quoted = proj₁
  ; deterministic = unique
  ; after = λ p c → following (proj₁ p) (proj₁ c) ,
      small-following {proj₁ p} {proj₁ c} (proj₂ p) (proj₂ c)
  ; runs-after = λ p c x i y → follows (proj₁ p) (proj₁ c) x i y
  }

-- The hypotheses: translations of programs both ways that keep what they
-- compute, lengthen by at most a constant, and are computed by programs of
-- the machine that receives the translated program as data.
record Acceptable (M : Machine) : Set where
  open Machine M
  field
    into : Program → Code
    out : Code → Program
    into-runs : ∀ f x y → Runs f x y ↔ Gives (proj₁ (into f)) x y
    out-runs : ∀ g x y → Gives (proj₁ g) x y ↔ Runs (out g) x y
    c-into c-out : ℕ
    into-length : ∀ f → len (into f) ≤ c-into + length f
    out-length : ∀ g → length (out g) ≤ c-out + len g
    into-program : Program
    into-computed : ∀ f → Runs into-program (quoted f) (proj₁ (into f))
    out-program : Code
    out-computed : ∀ g → Gives (proj₁ out-program) (proj₁ g) (quoted (out g))

module Transfer (M : Machine) (acc : Acceptable M) (S : Space) where
  open Space S
  open Acceptable acc
  open Over S using (Classification)
  module MM = Machine M
  module Mn = Notions M
  module Pn = Notions px
  module MO = Mn.On S
  module PO = Pn.On S

  private
    flip : ∀ {A B : Set} → A ↔ B → B ↔ A
    flip (f , g) = g , f

    computes-into : ∀ f E → Mn.Computes f E → Pn.Computes (into f) E
    computes-into f E (total , onto) =
      (λ n → let x , r , ex = total n in x , proj₁ (into-runs f _ _) r , ex) ,
      (λ x ex → let n , r = onto x ex in n , proj₁ (into-runs f _ _) r)

    computes-out : ∀ g E → Pn.Computes g E → Mn.Computes (out g) E
    computes-out g E (total , onto) =
      (λ n → let x , r , ex = total n in x , proj₁ (out-runs g _ _) r , ex) ,
      (λ x ex → let n , r = onto x ex in n , proj₁ (out-runs g _ _) r)

    short-into : ∀ k E → Mn.Short k E → Pn.Short (c-into + k) E
    short-into k E (f , le , comp) =
      into f , ≤-trans (into-length f) (+-monoʳ-≤ c-into le) , computes-into f E comp

    short-out : ∀ k E → Pn.Short k E → Mn.Short (c-out + k) E
    short-out k E (g , le , comp) =
      out g , ≤-trans (out-length g) (+-monoʳ-≤ c-out le) , computes-out g E comp

  -- An index test of M read on PX programs, and conversely.
  test-in : MM.Program → Code
  test-in p = Machine.after px (into p) out-program

  test-out : Code → MM.Program
  test-out p = MM.after (out p) into-program

  tested-in : ∀ p g q → Pn.Tested (test-in p) g q ↔ Mn.Tested p (out g) q
  tested-in p g q = to , from
    where
      to : Pn.Tested (test-in p) g q → Mn.Tested p (out g) q
      to (i , run′) with proj₁ (follows (proj₁ (into p)) (proj₁ out-program) (proj₁ g) i _) run′
      ... | x′ , made , ran with unique made (out-computed g)
      ...   | refl = i , proj₂ (into-runs p _ _) ran

      from : Mn.Tested p (out g) q → Pn.Tested (test-in p) g q
      from (i , ran) = i , proj₂ (follows (proj₁ (into p)) (proj₁ out-program) (proj₁ g) i _)
        (_ , out-computed g , proj₁ (into-runs p _ _) ran)

  tested-out : ∀ p f q → Mn.Tested (test-out p) f q ↔ Pn.Tested p (into f) q
  tested-out p f q = to , from
    where
      to : Mn.Tested (test-out p) f q → Pn.Tested p (into f) q
      to (i , run′) with proj₁ (MM.runs-after (out p) into-program (MM.quoted f) i _) run′
      ... | x′ , made , ran with MM.deterministic made (into-computed f)
      ...   | refl = i , proj₂ (out-runs p _ _) ran

      from : Pn.Tested p (into f) q → Mn.Tested (test-out p) f q
      from (i , ran) = i , proj₂ (MM.runs-after (out p) into-program (MM.quoted f) i _)
        (_ , into-computed f , proj₁ (out-runs p _ _) ran)

  -- A family of M read in PX with its bound shifted, and conversely.
  hits-in : ∀ u k E q → Pn.Hits (shiftᶜ c-out (into u)) k E q ↔ Mn.Hits u (c-out + k) E q
  hits-in u k E q =
    (λ { (i , v , ran , ev) → i , v , proj₂ (into-runs u _ _) (proj₁ (shifts c-out _ k q i v) ran) , ev }) ,
    (λ { (i , v , ran , ev) → i , v , proj₂ (shifts c-out _ k q i v) (proj₁ (into-runs u _ _) ran) , ev })

  hits-out : ∀ w k E q → Mn.Hits (out (shiftᶜ c-into w)) k E q ↔ Pn.Hits w (c-into + k) E q
  hits-out w k E q =
    (λ { (i , v , ran , ev) → i , v , proj₁ (shifts c-into _ k q i v) (proj₂ (out-runs (shiftᶜ c-into w) _ _) ran) , ev }) ,
    (λ { (i , v , ran , ev) → i , v , proj₁ (out-runs (shiftᶜ c-into w) _ _) (proj₂ (shifts c-into _ k q i v) ran) , ev })

  -- The Markov and K classes of M are those of PX.
  markov-in : ∀ A → MO.Markov A → PO.Markov A
  markov-in A (p , ok) = test-in p , λ x g comp →
    transport (λ q → flip (tested-in p g q)) (ok x (out g) (computes-out g (E x) comp))

  markov-out : ∀ A → PO.Markov A → MO.Markov A
  markov-out A (p , ok) = test-out p , λ x f comp →
    transport (λ q → flip (tested-out p f q)) (ok x (into f) (computes-into f (E x) comp))

  k-in : ∀ A → MO.Kolmogorov A → PO.Kolmogorov A
  k-in A (u , ok) = shiftᶜ c-out (into u) , λ k x short →
    transport (λ q → flip (hits-in u k (E x) q)) (ok (c-out + k) x (short-out k (E x) short))

  k-out : ∀ A → PO.Kolmogorov A → MO.Kolmogorov A
  k-out A (w , ok) = out (shiftᶜ c-into w) , λ k x short →
    transport (λ q → flip (hits-out w k (E x) q)) (ok (c-into + k) x (short-into k (E x) short))

  transfer : ∀ A → (MO.Markov A ↔ PO.Markov A) × (MO.Kolmogorov A ↔ PO.Kolmogorov A)
  transfer A = (markov-in A , markov-out A) , (k-in A , k-out A)
