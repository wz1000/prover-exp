{-# OPTIONS --safe #-}

-- Kolmogorov complexity with PX as the machine, against the length of
-- names. A program computes a Type-2 name of a point when it returns one of
-- the point's basis indices for every numeral, and every one of them for
-- some numeral. A program of length k computing a name gives a name of
-- length k + c; a name of length k of a point in some basic open gives a
-- program of length k + c′ computing a name. Both are PX programs built
-- around the given one, so the K classes are the same with either bound.
module Shared.Difference.Omega.PX.Complexity where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; +-monoˡ-≤)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Shared.Difference.Omega.Numbering using (module Numbering)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Interpreter using (opt; interpreter; case; none)
open import Shared.Difference.Omega.PX.Stages
open import Shared.Difference.Omega.PX.Codes
open import Shared.Difference.Omega.PX.Numbering using (numbering; enumerates; module C)
open import Shared.Difference.Omega.Classes numbering using (Space; Opens; module Over)

open Numbering numbering using (Bounded; Names)

Point = Tree → Set

-- f computes a Type-2 name of E.
Computes : Tree → Point → Set
Computes f E = (∀ n → ∃ λ x → Gives f (numeral n) x × E x) × (∀ x → E x → ∃ λ n → Gives f (numeral n) x)

-- K(E) ≤ k, with PX as the machine.
Short : ℕ → Point → Set
Short k E = ∃ λ f → len f ≤ k × Computes (proj₁ f) E

size-closure : ∀ t b → size (Clo (t ∙ Nil) b) ≡ size t + (4 + size b)
size-closure t b rewrite +-identityʳ (size t) | +-identityʳ (size b) =
  sym (trans (+-suc (size t) _) (cong suc (trans (+-suc (size t) _) (cong suc (+-suc (size t) _)))))

-- From a program computing a name, the name that returns its values one by one.
opaque
  wrapping : Tree
  wrapping = compile ("arg" ∷ "f" ∷ []) (bind "x" (V "f" ⋆ V "arg") (V "x" ⊗ K Nil))

wrap : Tree → Tree
wrap f = Clo (f ∙ Nil) wrapping

opaque
  unfolding wrapping

  wraps : ∀ f n x → Gives f (numeral n) x → Gives (wrap f) (numeral n) (x ∙ Nil)
  wraps f n x g = gives $ letᵉ (callᵉ (computed refl) (computed refl) g) (computed refl)

  small-wrap : ∀ {f} → Small f → Small (wrap f)
  small-wrap sf = _ , ((sf , _) , (toWitness {a? = small? wrapping} _ , _))

-- From a name, the program that returns the j-th member of stage s at the
-- numeral of (s , j), and otherwise the first member of the first nonempty stage.
nth : Tree → ℕ → Maybe Tree
nth (x ∙ rest) zero = just x
nth (x ∙ rest) (suc j) = nth rest j
nth (atom _) _ = nothing

nth-member : ∀ xs j {x} → nth xs j ≡ just x → x ∈ elements xs
nth-member (x ∙ rest) zero refl = here refl
nth-member (x ∙ rest) (suc j) eq = there (nth-member rest j eq)

member-nth : ∀ xs {x} → x ∈ elements xs → ∃ λ j → nth xs j ≡ just x
member-nth (x ∙ rest) (here refl) = zero , refl
member-nth (x ∙ rest) (there mem) with member-nth rest mem
... | j , eq = suc j , eq

opaque
  picker : Tree
  picker = program
    (split (V "arg") "self" "xj"
      (split (V "xj") "xs" "j"
        (split (V "xs") "x" "rest"
          (split (V "j") "_" "j′" (V "self" ⋆ (V "self" ⊗ (V "rest" ⊗ V "j′"))) (V "x" ⊗ K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  picks : ∀ xs j → Gives picker (picker ∙ xs ∙ numeral j) (opt (nth xs j))
  picks (atom _) j = gives (computed refl)
  picks (x ∙ rest) zero = gives (computed refl)
  picks (x ∙ rest) (suc j) =
    gives $ step refl $ step refl $ step refl $ step refl $ invoke refl refl (picks rest j)

opaque
  seeker : Tree
  seeker = program
    (split (V "arg") "self" "es"
      (split (V "es") "e" "s"
        (bind "xs" (K stager ⋆ (V "e" ⊗ V "s"))
          (split (V "xs") "x" "_" (V "x") (V "self" ⋆ (V "self" ⊗ (V "e" ⊗ (K (atom "S") ⊗ V "s"))))))
        (K Nil))
      (K Nil))

  seeks : ∀ e m s y → y ∈ stage e (m + s) →
    ∃ λ x → Gives seeker (seeker ∙ e ∙ numeral s) x × ∃ λ s′ → x ∈ stage e s′
  seeks e m s y mem with stageAt e (diagonal s) in at | stages e s
  ... | x ∙ rest | st = x , gives (step refl $ step refl $ letᵉ (invoke refl refl st) (computed refl)) ,
    s , subst (λ t → x ∈ elements t) (sym at) (here refl)
  seeks e zero s y mem | atom _ | st = ⊥-elim (empty (subst (λ t → y ∈ elements t) at mem))
    where
      empty : y ∈ [] → ⊥
      empty ()
  seeks e (suc m) s y mem | atom _ | st with seeks e m (suc s) y (subst (λ k → y ∈ stage e k) (sym (+-suc m s)) mem)
  ... | x , g , found = x ,
    gives (step refl $ step refl $ letᵉ (invoke refl refl st) $ atomᵉ (computed refl) (invoke refl refl g)) ,
    found

opaque
  listing : Tree
  listing = compile ("arg" ∷ "e" ∷ [])
    (bind "sj" (K unpairer ⋆ (K unpairer ⊗ V "arg"))
      (split (V "sj") "s" "j"
        (bind "xs" (K stager ⋆ (V "e" ⊗ V "s"))
          (bind "r" (K picker ⋆ (K picker ⊗ (V "xs" ⊗ V "j")))
            (split (V "r") "x" "_" (V "x") (K seeker ⋆ (K seeker ⊗ (V "e" ⊗ K Zero))))))
        (K Nil)))

list : Tree → Tree
list e = Clo (e ∙ Nil) listing

opaque
  unfolding listing

  lists : ∀ e n → (∃ λ y → ∃ λ s → y ∈ stage e s) →
    ∃ λ x → Gives (list e) (numeral n) x × ∃ λ s → x ∈ stage e s
  lists e n (y , s₀ , mem) with diagonal n | unpairs n
  ... | s , j | u with nth (stageAt e (diagonal s)) j in found | picks (stageAt e (diagonal s)) j
  ...   | just x | p = x ,
    gives (letᵉ (invoke refl refl u) $ step refl $ letᵉ (invoke refl refl (stages e s)) $
      letᵉ (invoke refl refl p) (computed refl)) ,
    s , nth-member _ j found
  ...   | nothing | p with seeks e s₀ 0 y (subst (λ k → y ∈ stage e k) (sym (+-identityʳ s₀)) mem)
  ...     | x , g , at = x ,
    gives (letᵉ (invoke refl refl u) $ step refl $ letᵉ (invoke refl refl (stages e s)) $
      letᵉ (invoke refl refl p) $ atomᵉ (computed refl) (invoke refl refl g)) ,
    at

  listed-at : ∀ e n s j x → diagonal n ≡ (s , j) → nth (stageAt e (diagonal s)) j ≡ just x →
    Gives (list e) (numeral n) x
  listed-at e n s j x at found = gives $ letᵉ (invoke refl refl u) $ step refl $
    letᵉ (invoke refl refl (stages e s)) $ letᵉ (invoke refl refl p) (computed refl)
    where
      u : Gives unpairer (unpairer ∙ numeral n) (numeral s ∙ numeral j)
      u = subst (λ m → Gives unpairer (unpairer ∙ numeral n) (numeral (proj₁ m) ∙ numeral (proj₂ m)))
        at (unpairs n)
      p : Gives picker (picker ∙ stageAt e (diagonal s) ∙ numeral j) (x ∙ Nil)
      p = subst (λ m → Gives picker (picker ∙ stageAt e (diagonal s) ∙ numeral j) (opt m)) found
        (picks (stageAt e (diagonal s)) j)

opaque
  unfolding listing stager unpairer picker seeker interpreter case none

  small-list : ∀ {e} → Small e → Small (list e)
  small-list se = _ , ((se , _) , (toWitness {a? = small? listing} _ , _))

private
  staged : ∀ e x → C.W e x → ∃ λ s → x ∈ stage (proj₁ e) s
  staged e x w = C.appears e x w

  unstaged : ∀ e x s → x ∈ stage (proj₁ e) s → C.W e x
  unstaged e x s mem = suc s , ∈-++⁺ˡ mem

wrapᶜ : Code → Code
wrapᶜ (f , sf) = wrap f , small-wrap {f} sf

listᶜ : Code → Code
listᶜ (e , se) = list e , small-list {e} se

-- Both maps on codes are PX programs.
wrapper lister : Tree
wrapper = program (K (atom "Clo") ⊗ ((V "arg" ⊗ K Nil) ⊗ (K wrapping ⊗ K Nil)))
lister = program (K (atom "Clo") ⊗ ((V "arg" ⊗ K Nil) ⊗ (K listing ⊗ K Nil)))

wrapping-computed : ∀ f → Gives wrapper f (wrap f)
wrapping-computed f = gives (computed refl)

listing-computed : ∀ e → Gives lister e (list e)
listing-computed e = gives (computed refl)

-- A program computing a name of E, wrapped, is a name of E.
wrapped : ∀ f E → Computes (proj₁ f) E → Names (wrapᶜ f) E
wrapped (f , sf) E (total , onto) = from , to
  where
    from : ∀ x → C.W (wrapᶜ (f , sf)) x → E x
    from x w with proj₁ (enumerates (wrapᶜ (f , sf)) x) w
    ... | i , xs , g , mem with total i
    ...   | y , gy , ey with unique g (wraps f i y gy)
    ...     | refl with mem
    ...       | here refl = ey

    to : ∀ x → E x → C.W (wrapᶜ (f , sf)) x
    to x ex with onto x ex
    ... | n , g = proj₂ (enumerates (wrapᶜ (f , sf)) x) (n , x ∙ Nil , wraps f n x g , here refl)

-- A name of a nonempty E, listed, computes a name of E.
listed-computes : ∀ e E → (∃ λ y → E y) → Names e E → Computes (list (proj₁ e)) E
listed-computes (e , se) E (y , ey) (into , onto) = total , every
  where
    code = (e , se)

    total : ∀ n → ∃ λ x → Gives (list e) (numeral n) x × E x
    total n with lists e n (y , staged code y (onto y ey))
    ... | x , g , s , mem = x , g , into x (unstaged code x s mem)

    every : ∀ x → E x → ∃ λ n → Gives (list e) (numeral n) x
    every x ex with staged code x (onto x ex)
    ... | s , mem with member-nth (stageAt e (diagonal s)) mem
    ...   | j , found with reached s j
    ...     | n , at = n , listed-at e n s j x at found

-- A program of length k computing a name gives a name of length k + 4 + |wrapping|.
short-bounded : ∀ k E → Short k E → Bounded (k + (4 + size wrapping)) E
short-bounded k E (f , le , computes) =
  wrapᶜ f , subst (_≤ k + (4 + size wrapping)) (sym (size-closure (proj₁ f) wrapping))
    (+-monoˡ-≤ _ le) , wrapped f E computes

-- A name of length k of a point in some basic open gives a program of length
-- k + 4 + |listing| computing a name.
bounded-short : ∀ k E → (∃ λ y → E y) → Bounded k E → Short (k + (4 + size listing)) E
bounded-short k E inhabited (e , le , names) =
  listᶜ e , subst (_≤ k + (4 + size listing)) (sym (size-closure (proj₁ e) listing))
    (+-monoˡ-≤ _ le) , listed-computes e E inhabited names

-- The K classes with either bound, on a space where every point lies in a basic open.
module Classes (S : Space) where
  open Space S
  open Over S

  KWith : (ℕ → Point → Set) → Opens → Classification → Set
  KWith B U A = ∀ k x → B k (E x) → Literal (InOpen U k x) (A x)

  -- KWith Bounded is the K class of Classes.
  shorter : ∀ U A → KWith Bounded U A → KWith Short (λ k → U (k + (4 + size wrapping))) A
  shorter U A ok k x short = ok _ x (short-bounded k (E x) short)

  longer : (∀ x → ∃ λ y → E x y) →
    ∀ U A → KWith Short U A → KWith Bounded (λ k → U (k + (4 + size listing))) A
  longer covered U A ok k x named = ok _ x (bounded-short k (E x) (covered x) named)
