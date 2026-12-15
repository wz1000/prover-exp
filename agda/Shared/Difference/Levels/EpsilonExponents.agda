{-# OPTIONS --safe #-}

-- The power ω^a as a power block, for a of any order of exponents: a
-- decidable strict total order, well-founded and with a least element 0,
-- whose proofs are unique and whose members are coded by numbers. A rank is a
-- limit part, a non-increasing list of exponents in (0, a), and a finite
-- part, compared lexicographically; the natural sum inserts the exponents of
-- one limit part into the other, as in CnfBlock, which is the case of Cantor
-- normal forms. Well-foundedness comes from that of the exponents, by the
-- argument of Ordinals/Cantor.
module Shared.Difference.Levels.EpsilonExponents where

open import Shared.Difference.Levels.Powers using (Power; pairCode; paired)
open import Shared.Difference.Levels.Presentation using (flip)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Levels.CnfBlock using (diagBound)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; toℕ-fromℕ<)
open import Data.List using (List; []; _∷_)
open import Data.Nat as ℕ using (ℕ; zero; suc; _+_; _*_; z≤n; s≤s)
open import Data.Nat.DivMod using (_mod_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using
  (+-monoˡ-<; +-monoʳ-<; <-≤-trans; +-mono-≤; *-monoˡ-≤; <-cmp; m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no; ¬_)

record Exponents : Set₁ where
  infix 4 _≺_
  field
    X : Set
    _≺_ : X → X → Set
    _≺?_ : ∀ x y → Dec (x ≺ y)
    unique : ∀ {x y} (p q : x ≺ y) → p ≡ q
    irreflexive : ∀ {x} → x ≺ x → ⊥
    transitive : ∀ {x y z} → x ≺ y → y ≺ z → x ≺ z
    compare : ∀ x y → x ≺ y ⊎ x ≡ y ⊎ y ≺ x
    accessible : ∀ x → Acc _≺_ x
    nought : X
    least : ∀ x → x ≺ nought → ⊥
    encode : X → ℕ
    decode : ℕ → X
    decoded : ∀ x → decode (encode x) ≡ x

module Over (Ex : Exponents) where
  open Exponents Ex

  infix 4 _≼_ _<ᴸ_
  _≼_ : X → X → Set
  x ≼ y = x ≺ y ⊎ x ≡ y

  asym : ∀ {x y} → x ≺ y → ¬ y ≺ x
  asym p q = irreflexive (transitive p q)

  _≟_ : ∀ x y → Dec (x ≡ y)
  x ≟ y with compare x y
  ... | inj₁ p = no λ { refl → irreflexive p }
  ... | inj₂ (inj₁ eq) = yes eq
  ... | inj₂ (inj₂ p) = no λ { refl → irreflexive p }

  _≼?_ : ∀ x y → Dec (x ≼ y)
  x ≼? y with compare x y
  ... | inj₁ p = yes (inj₁ p)
  ... | inj₂ (inj₁ eq) = yes (inj₂ eq)
  ... | inj₂ (inj₂ p) = no λ { (inj₁ q) → asym p q ; (inj₂ refl) → irreflexive p }

  not≺ : ∀ {x y} → ¬ x ≺ y → y ≼ x
  not≺ {x} {y} n with compare x y
  ... | inj₁ p = ⊥-elim (n p)
  ... | inj₂ (inj₁ refl) = inj₂ refl
  ... | inj₂ (inj₂ p) = inj₁ p

  noughtFirst : ∀ x → nought ≼ x
  noughtFirst x = not≺ (least x)

  ≼-unique : ∀ {x y} (p q : x ≼ y) → p ≡ q
  ≼-unique (inj₁ p) (inj₁ q) = cong inj₁ (unique p q)
  ≼-unique (inj₁ p) (inj₂ refl) = ⊥-elim (irreflexive p)
  ≼-unique (inj₂ refl) (inj₁ q) = ⊥-elim (irreflexive q)
  ≼-unique (inj₂ refl) (inj₂ refl) = refl

  -- Lists of exponents, read as ω^x₁ + ⋯ + ω^xₖ, compared lexicographically.
  data _<ᴸ_ : List X → List X → Set where
    nil< : ∀ {y m} → [] <ᴸ y ∷ m
    head< : ∀ {x y l m} → x ≺ y → x ∷ l <ᴸ y ∷ m
    tail< : ∀ {x l m} → l <ᴸ m → x ∷ l <ᴸ x ∷ m

  <ᴸ-trans : ∀ {l m n} → l <ᴸ m → m <ᴸ n → l <ᴸ n
  <ᴸ-trans nil< (head< _) = nil<
  <ᴸ-trans nil< (tail< _) = nil<
  <ᴸ-trans (head< p) (head< q) = head< (transitive p q)
  <ᴸ-trans (head< p) (tail< _) = head< p
  <ᴸ-trans (tail< _) (head< q) = head< q
  <ᴸ-trans (tail< p) (tail< q) = tail< (<ᴸ-trans p q)

  <ᴸ-irrefl : ∀ {l} → ¬ l <ᴸ l
  <ᴸ-irrefl (head< p) = irreflexive p
  <ᴸ-irrefl (tail< p) = <ᴸ-irrefl p

  <ᴸ-asym : ∀ {l m} → l <ᴸ m → ¬ m <ᴸ l
  <ᴸ-asym p q = <ᴸ-irrefl (<ᴸ-trans p q)

  <ᴸ-unique : ∀ {l m} (p q : l <ᴸ m) → p ≡ q
  <ᴸ-unique nil< nil< = refl
  <ᴸ-unique (head< p) (head< q) = cong head< (unique p q)
  <ᴸ-unique (head< p) (tail< _) = ⊥-elim (irreflexive p)
  <ᴸ-unique (tail< _) (head< q) = ⊥-elim (irreflexive q)
  <ᴸ-unique (tail< p) (tail< q) = cong tail< (<ᴸ-unique p q)

  data Order (l m : List X) : Set where
    less : l <ᴸ m → Order l m
    same : l ≡ m → Order l m
    more : m <ᴸ l → Order l m

  compareᴸ : ∀ l m → Order l m
  compareᴸ [] [] = same refl
  compareᴸ [] (_ ∷ _) = less nil<
  compareᴸ (_ ∷ _) [] = more nil<
  compareᴸ (x ∷ l) (y ∷ m) with compare x y
  ... | inj₁ p = less (head< p)
  ... | inj₂ (inj₂ p) = more (head< p)
  ... | inj₂ (inj₁ refl) with compareᴸ l m
  ...   | less q = less (tail< q)
  ...   | same refl = same refl
  ...   | more q = more (tail< q)

  _<ᴸ?_ : ∀ l m → Dec (l <ᴸ m)
  l <ᴸ? m with compareᴸ l m
  ... | less p = yes p
  ... | same refl = no <ᴸ-irrefl
  ... | more p = no (<ᴸ-asym p)

  _≟ᴸ_ : ∀ l m → Dec (l ≡ m)
  l ≟ᴸ m with compareᴸ l m
  ... | less p = no λ { refl → <ᴸ-irrefl p }
  ... | same eq = yes eq
  ... | more p = no λ { refl → <ᴸ-irrefl p }

  not<ᴸ : ∀ {l m} → ¬ l <ᴸ m → m <ᴸ l ⊎ m ≡ l
  not<ᴸ {l} {m} n with compareᴸ l m
  ... | less p = ⊥-elim (n p)
  ... | same refl = inj₂ refl
  ... | more p = inj₁ p

  -- The leading exponent, 0 for the empty list.
  first : List X → X
  first [] = nought
  first (x ∷ _) = x

  data Sorted : List X → Set where
    [] : Sorted []
    cons : ∀ {x l} → Sorted l → first l ≼ x → Sorted (x ∷ l)

  sorted-unique : ∀ {l} (p q : Sorted l) → p ≡ q
  sorted-unique [] [] = refl
  sorted-unique (cons p p′) (cons q q′) rewrite sorted-unique p q | ≼-unique p′ q′ = refl

  sorted? : ∀ l → Dec (Sorted l)
  sorted? [] = yes []
  sorted? (x ∷ l) with sorted? l | first l ≼? x
  ... | yes s | yes p = yes (cons s p)
  ... | no ¬s | _ = no λ { (cons s _) → ¬s s }
  ... | yes _ | no ¬p = no λ { (cons _ p) → ¬p p }

  first-mono : ∀ {l m} → l <ᴸ m → first l ≼ first m
  first-mono {m = y ∷ _} nil< = noughtFirst y
  first-mono (head< p) = inj₁ p
  first-mono (tail< _) = inj₂ refl

  -- Insertion of an exponent, and the natural sum.
  insert : X → List X → List X
  insert e [] = e ∷ []
  insert e (x ∷ l) with x ≺? e
  ... | yes _ = e ∷ x ∷ l
  ... | no _ = x ∷ insert e l

  insertYes : ∀ {e x} l → x ≺ e → insert e (x ∷ l) ≡ e ∷ x ∷ l
  insertYes {e} {x} l p with x ≺? e
  ... | yes _ = refl
  ... | no n = ⊥-elim (n p)

  insertNo : ∀ {e x} l → ¬ x ≺ e → insert e (x ∷ l) ≡ x ∷ insert e l
  insertNo {e} {x} l n with x ≺? e
  ... | yes p = ⊥-elim (n p)
  ... | no _ = refl

  insert-nonempty : ∀ e l → [] <ᴸ insert e l
  insert-nonempty e [] = nil<
  insert-nonempty e (x ∷ l) with x ≺? e
  ... | yes _ = nil<
  ... | no _ = nil<

  first-insert : ∀ e l → first (insert e l) ≡ e ⊎ first (insert e l) ≡ first l
  first-insert e [] = inj₁ refl
  first-insert e (x ∷ l) with x ≺? e
  ... | yes _ = inj₁ refl
  ... | no _ = inj₂ refl

  insert-sorted : ∀ {e l} → Sorted l → Sorted (insert e l)
  insert-sorted {e} [] = cons [] (noughtFirst e)
  insert-sorted {e} (cons {x} {l} sl p) with x ≺? e
  ... | yes q = cons (cons sl p) (inj₁ q)
  ... | no nq = cons (insert-sorted sl) (bound (first-insert e l))
    where
      bound : first (insert e l) ≡ e ⊎ first (insert e l) ≡ first l → first (insert e l) ≼ x
      bound (inj₁ eq) = subst (_≼ x) (sym eq) (not≺ nq)
      bound (inj₂ eq) = subst (_≼ x) (sym eq) p

  -- A list led by a lower exponent is below c inserted into m, if m is led by at most c.
  under-insert : ∀ {a l c m} → a ≺ c → Sorted m → first m ≼ c → a ∷ l <ᴸ insert c m
  under-insert p [] _ = head< p
  under-insert {c = c} p (cons {d₁} _ _) le with d₁ ≺? c | le
  ... | yes _ | _ = head< p
  ... | no n | inj₁ q = ⊥-elim (n q)
  ... | no n | inj₂ refl = head< p

  insert-mono : ∀ e {l m} → Sorted l → Sorted m → l <ᴸ m → insert e l <ᴸ insert e m
  insert-mono e _ (cons {c} {d} _ _) nil< with c ≺? e
  ... | yes _ = tail< nil<
  ... | no n with compare e c
  ...   | inj₁ q = head< q
  ...   | inj₂ (inj₁ refl) = tail< (insert-nonempty e d)
  ...   | inj₂ (inj₂ q) = ⊥-elim (n q)
  insert-mono e (cons {a} sl _) (cons sm _) (tail< p) with a ≺? e
  ... | yes _ = tail< (tail< p)
  ... | no _ = tail< (insert-mono e sl sm p)
  insert-mono e (cons {a} _ _) (cons {c} sm pm) (head< p) with a ≺? e | c ≺? e
  ... | yes _ | yes _ = tail< (head< p)
  ... | no na | yes ce = ⊥-elim (na (transitive p ce))
  ... | no _ | no _ = head< p
  ... | yes _ | no nc with compare e c
  ...   | inj₁ q = head< q
  ...   | inj₂ (inj₁ refl) = tail< (under-insert p sm pm)
  ...   | inj₂ (inj₂ q) = ⊥-elim (nc q)

  infixl 6 _⊕ₙ_
  _⊕ₙ_ : List X → List X → List X
  [] ⊕ₙ m = m
  (e ∷ l) ⊕ₙ m = insert e (l ⊕ₙ m)

  ⊕-sorted : ∀ {l m} → Sorted l → Sorted m → Sorted (l ⊕ₙ m)
  ⊕-sorted [] sm = sm
  ⊕-sorted (cons sl _) sm = insert-sorted (⊕-sorted sl sm)

  ⊕-right : ∀ {l m m′} → Sorted l → Sorted m → Sorted m′ → m <ᴸ m′ → l ⊕ₙ m <ᴸ l ⊕ₙ m′
  ⊕-right [] _ _ p = p
  ⊕-right (cons {e} sl _) sm sm′ p = insert-mono e (⊕-sorted sl sm) (⊕-sorted sl sm′) (⊕-right sl sm sm′ p)

  -- Insertions commute.
  private
    commLess : ∀ {e e′} → e ≺ e′ → ∀ l → insert e (insert e′ l) ≡ insert e′ (insert e l)
    commLess {e} {e′} lt [] = trans (insertNo [] (asym lt)) (sym (insertYes [] lt))
    commLess {e} {e′} lt (a ∷ b) = cases (a ≺? e) (a ≺? e′)
      where
        open ≡-Reasoning
        cases : Dec (a ≺ e) → Dec (a ≺ e′) → insert e (insert e′ (a ∷ b)) ≡ insert e′ (insert e (a ∷ b))
        cases (yes ae) (yes ae′) = begin
          insert e (insert e′ (a ∷ b)) ≡⟨ cong (insert e) (insertYes b ae′) ⟩
          insert e (e′ ∷ a ∷ b) ≡⟨ insertNo (a ∷ b) (asym lt) ⟩
          e′ ∷ insert e (a ∷ b) ≡⟨ cong (e′ ∷_) (insertYes b ae) ⟩
          e′ ∷ e ∷ a ∷ b ≡⟨ sym (insertYes (a ∷ b) lt) ⟩
          insert e′ (e ∷ a ∷ b) ≡⟨ cong (insert e′) (sym (insertYes b ae)) ⟩
          insert e′ (insert e (a ∷ b)) ∎
        cases (yes ae) (no nae′) = ⊥-elim (nae′ (transitive ae lt))
        cases (no nae) (yes ae′) = begin
          insert e (insert e′ (a ∷ b)) ≡⟨ cong (insert e) (insertYes b ae′) ⟩
          insert e (e′ ∷ a ∷ b) ≡⟨ insertNo (a ∷ b) (asym lt) ⟩
          e′ ∷ insert e (a ∷ b) ≡⟨ cong (e′ ∷_) (insertNo b nae) ⟩
          e′ ∷ a ∷ insert e b ≡⟨ sym (insertYes (insert e b) ae′) ⟩
          insert e′ (a ∷ insert e b) ≡⟨ cong (insert e′) (sym (insertNo b nae)) ⟩
          insert e′ (insert e (a ∷ b)) ∎
        cases (no nae) (no nae′) = begin
          insert e (insert e′ (a ∷ b)) ≡⟨ cong (insert e) (insertNo b nae′) ⟩
          insert e (a ∷ insert e′ b) ≡⟨ insertNo (insert e′ b) nae ⟩
          a ∷ insert e (insert e′ b) ≡⟨ cong (a ∷_) (commLess lt b) ⟩
          a ∷ insert e′ (insert e b) ≡⟨ sym (insertNo (insert e b) nae′) ⟩
          insert e′ (a ∷ insert e b) ≡⟨ cong (insert e′) (sym (insertNo b nae)) ⟩
          insert e′ (insert e (a ∷ b)) ∎

  insert-comm : ∀ e e′ l → insert e (insert e′ l) ≡ insert e′ (insert e l)
  insert-comm e e′ l with compare e e′
  ... | inj₁ p = commLess p l
  ... | inj₂ (inj₁ refl) = refl
  ... | inj₂ (inj₂ p) = sym (commLess p l)

  insert-⊕ : ∀ e l m → insert e (l ⊕ₙ m) ≡ l ⊕ₙ insert e m
  insert-⊕ e [] m = refl
  insert-⊕ e (e′ ∷ l) m = trans (insert-comm e e′ (l ⊕ₙ m)) (cong (insert e′) (insert-⊕ e l m))

  -- Inserting the leading exponent or a larger one puts it in front.
  insert-top : ∀ {e l} → Sorted l → first l ≼ e → insert e l ≡ e ∷ l
  insert-top [] _ = refl
  insert-top (cons {a} {b} _ _) (inj₁ p) = insertYes b p
  insert-top (cons {a} {b} sb p′) (inj₂ refl) =
    trans (insertNo b irreflexive) (cong (a ∷_) (insert-top sb p′))

  ⊕-[] : ∀ {l} → Sorted l → l ⊕ₙ [] ≡ l
  ⊕-[] [] = refl
  ⊕-[] (cons {e} {l′} sl′ p) = trans (cong (insert e) (⊕-[] sl′)) (insert-top sl′ p)

  ⊕-comm : ∀ {l m} → Sorted l → Sorted m → l ⊕ₙ m ≡ m ⊕ₙ l
  ⊕-comm [] sm = sym (⊕-[] sm)
  ⊕-comm {m = m} (cons {e} {l′} sl′ p) sm = begin
    insert e (l′ ⊕ₙ m) ≡⟨ cong (insert e) (⊕-comm sl′ sm) ⟩
    insert e (m ⊕ₙ l′) ≡⟨ insert-⊕ e m l′ ⟩
    m ⊕ₙ insert e l′ ≡⟨ cong (m ⊕ₙ_) (insert-top sl′ p) ⟩
    m ⊕ₙ (e ∷ l′) ∎
    where open ≡-Reasoning

  ⊕-left : ∀ {l l′ m} → Sorted l → Sorted l′ → Sorted m → l <ᴸ l′ → l ⊕ₙ m <ᴸ l′ ⊕ₙ m
  ⊕-left sl sl′ sm p = subst₂ _<ᴸ_ (⊕-comm sm sl) (⊕-comm sm sl′) (⊕-right sm sl sl′ p)

  -- Codes, decoded with the code as fuel.
  enc : List X → ℕ
  enc [] = 0
  enc (x ∷ l) = suc (pairCode (encode x) (enc l))

  dec : ℕ → ℕ → List X
  dec zero _ = []
  dec (suc f) zero = []
  dec (suc f) (suc c) = decode (proj₁ (diagonal c)) ∷ dec f (proj₂ (diagonal c))

  dec-enc : ∀ l f → enc l ℕ.< f → dec f (enc l) ≡ l
  dec-enc [] (suc f) _ = refl
  dec-enc (x ∷ l) (suc f) (s≤s lt) rewrite paired (encode x) (enc l) =
    cong₂ _∷_ (decoded x) (dec-enc l f (ℕₚ.≤-<-trans (ℕₚ.m≤n+m (enc l) (encode x)) sum<))
    where
      sum< : encode x + enc l ℕ.< f
      sum< = ℕₚ.≤-<-trans (subst (λ q → proj₁ q + proj₂ q ℕ.≤ pairCode (encode x) (enc l))
        (paired (encode x) (enc l)) (diagBound (pairCode (encode x) (enc l)))) lt

  -- Every exponent above 0 and below a.
  data Below (a : X) : List X → Set where
    [] : Below a []
    _∷_ : ∀ {e l} → nought ≺ e × e ≺ a → Below a l → Below a (e ∷ l)

  below-unique : ∀ {a l} (p q : Below a l) → p ≡ q
  below-unique [] [] = refl
  below-unique ((p₁ , p₂) ∷ ps) ((q₁ , q₂) ∷ qs)
    rewrite unique p₁ q₁ | unique p₂ q₂ | below-unique ps qs = refl

  below? : ∀ a l → Dec (Below a l)
  below? a [] = yes []
  below? a (e ∷ l) with nought ≺? e | e ≺? a | below? a l
  ... | yes p | yes q | yes r = yes ((p , q) ∷ r)
  ... | no ¬p | _ | _ = no λ { ((p , _) ∷ _) → ¬p p }
  ... | yes _ | no ¬q | _ = no λ { ((_ , q) ∷ _) → ¬q q }
  ... | yes _ | yes _ | no ¬r = no λ { (_ ∷ r) → ¬r r }

  insert-below : ∀ {a e l} → nought ≺ e × e ≺ a → Below a l → Below a (insert e l)
  insert-below p [] = p ∷ []
  insert-below {e = e} p (_∷_ {e′} q r) with e′ ≺? e
  ... | yes _ = p ∷ (q ∷ r)
  ... | no _ = q ∷ insert-below p r

  ⊕-below : ∀ {a l m} → Below a l → Below a m → Below a (l ⊕ₙ m)
  ⊕-below [] r = r
  ⊕-below (p ∷ q) r = insert-below p (⊕-below q r)

  -- Well-founded on the sorted lists, from the exponents.
  _<ᴺ_ : List X → List X → Set
  l <ᴺ m = Sorted l × l <ᴸ m

  private
    Low : List X → Set
    Low l = ∀ {m} → m <ᴺ l → Acc _<ᴺ_ m

    Lower : X → Set
    Lower x = ∀ {y} → y ≺ x → Acc _≺_ y

    nothing-below : Acc _<ᴺ_ []
    nothing-below = acc λ { (_ , ()) }

    below-power : ∀ {y l x} → Sorted (y ∷ l) → y ≺ x → l <ᴸ x ∷ []
    below-power (cons [] _) p = nil<
    below-power (cons (cons _ _) q) p = head< (lift q p)
      where
        lift : ∀ {z y x} → z ≼ y → y ≺ x → z ≺ x
        lift (inj₁ q) p = transitive q p
        lift (inj₂ refl) p = p

    mutual
      power : ∀ {x l} → Acc _≺_ x → Acc _<ᴺ_ l → Acc _<ᴺ_ (x ∷ l)
      power (acc rx) al = over rx al

      over : ∀ {x l} → Lower x → Acc _<ᴺ_ l → Acc _<ᴺ_ (x ∷ l)
      over rx (acc rl) = acc λ { (n , p) → lesser rx rl n p }

      lesser : ∀ {x l m} → Lower x → Low l → Sorted m → m <ᴸ x ∷ l → Acc _<ᴺ_ m
      lesser rx rl [] _ = nothing-below
      lesser rx rl n (head< p) = under rx n (head< p)
      lesser rx rl (cons n _) (tail< p) = over rx (rl (n , p))

      -- Everything below ω^x.
      under : ∀ {x m} → Lower x → Sorted m → m <ᴸ x ∷ [] → Acc _<ᴺ_ m
      under rx [] _ = nothing-below
      under rx n@(cons n₂ _) (head< p) = power (rx p) (under rx n₂ (below-power n p))

  sorted-accessible : ∀ {l} → Sorted l → Acc _<ᴺ_ l
  sorted-accessible [] = nothing-below
  sorted-accessible (cons {x} sl _) = power (accessible x) (sorted-accessible sl)

  private
    flipMod : ∀ t → suc t mod 2 ≡ flip (t mod 2)
    flipMod zero = refl
    flipMod (suc zero) = refl
    flipMod (suc (suc t)) = flipMod t

  module Block (a : X) where
    -- Limit parts.
    Lim : Set
    Lim = Σ (List X) λ l → Sorted l × Below a l

    lim≡ : ∀ {x y : Lim} → proj₁ x ≡ proj₁ y → x ≡ y
    lim≡ {l , p , q} {.l , p′ , q′} refl rewrite sorted-unique p p′ | below-unique q q′ = refl

    zeroLim : Lim
    zeroLim = [] , [] , []

    _⊕ₗ_ : Lim → Lim → Lim
    (l , sl , bl) ⊕ₗ (m , sm , bm) = l ⊕ₙ m , ⊕-sorted sl sm , ⊕-below bl bm

    _<ₗ_ : Lim → Lim → Set
    x <ₗ y = proj₁ x <ᴸ proj₁ y

    limAcc : ∀ x → Acc _<ₗ_ x
    limAcc x = from x (sorted-accessible (proj₁ (proj₂ x)))
      where
        from : ∀ x → Acc _<ᴺ_ (proj₁ x) → Acc _<ₗ_ x
        from x (acc rs) = acc λ {y} p → from y (rs (proj₁ (proj₂ y) , p))

    check : List X → Lim
    check l with sorted? l | below? a l
    ... | yes p | yes q = l , p , q
    ... | _ | _ = zeroLim

    checked : ∀ x → check (proj₁ x) ≡ x
    checked (l , p , q) with sorted? l | below? a l
    ... | yes _ | yes _ = lim≡ refl
    ... | no np | _ = ⊥-elim (np p)
    ... | yes _ | no nq = ⊥-elim (nq q)

    -- Ranks λ + n.
    B : Set
    B = Lim × ℕ

    infix 4 _⊏_
    _⊏_ : B → B → Set
    (x , n) ⊏ (y , m) = proj₁ x <ᴸ proj₁ y ⊎ (proj₁ x ≡ proj₁ y × n ℕ.< m)

    _⊏?_ : ∀ v w → Dec (v ⊏ w)
    (x , n) ⊏? (y , m) with proj₁ x <ᴸ? proj₁ y | proj₁ x ≟ᴸ proj₁ y | n ℕ.<? m
    ... | yes p | _ | _ = yes (inj₁ p)
    ... | no _ | yes eq | yes q = yes (inj₂ (eq , q))
    ... | no np | yes _ | no nq = no λ { (inj₁ p) → np p ; (inj₂ (_ , q)) → nq q }
    ... | no np | no ne | _ = no λ { (inj₁ p) → np p ; (inj₂ (eq , _)) → ne eq }

    irreflexive⊏ : ∀ {v} → v ⊏ v → ⊥
    irreflexive⊏ (inj₁ p) = <ᴸ-irrefl p
    irreflexive⊏ (inj₂ (_ , q)) = ℕₚ.<-irrefl refl q

    transitive⊏ : ∀ {u v w} → u ⊏ v → v ⊏ w → u ⊏ w
    transitive⊏ (inj₁ p) (inj₁ q) = inj₁ (<ᴸ-trans p q)
    transitive⊏ {u} (inj₁ p) (inj₂ (eq , _)) = inj₁ (subst (proj₁ (proj₁ u) <ᴸ_) eq p)
    transitive⊏ {w = w} (inj₂ (eq , _)) (inj₁ q) = inj₁ (subst (_<ᴸ proj₁ (proj₁ w)) (sym eq) q)
    transitive⊏ (inj₂ (eq , p)) (inj₂ (eq′ , q)) = inj₂ (trans eq eq′ , ℕₚ.<-trans p q)

    trichotomous : ∀ v w → v ⊏ w ⊎ v ≡ w ⊎ w ⊏ v
    trichotomous (x , n) (y , m) with compareᴸ (proj₁ x) (proj₁ y)
    ... | less p = inj₁ (inj₁ p)
    ... | more p = inj₂ (inj₂ (inj₁ p))
    ... | same eq with <-cmp n m
    ...   | tri< q _ _ = inj₁ (inj₂ (eq , q))
    ...   | tri≈ _ refl _ = inj₂ (inj₁ (cong₂ _,_ (lim≡ eq) refl))
    ...   | tri> _ _ q = inj₂ (inj₂ (inj₂ (sym eq , q)))

    accessible⊏ : ∀ v → Acc _⊏_ v
    accessible⊏ (x , n) = outer x (limAcc x) n (<-wellFounded n)
      where
        outer : ∀ x → Acc _<ₗ_ x → ∀ n → Acc ℕ._<_ n → Acc _⊏_ (x , n)
        outer x (acc rx) = inner
          where
            inner : ∀ n → Acc ℕ._<_ n → Acc _⊏_ (x , n)
            inner n (acc rn) = acc λ
              { {y , m} (inj₁ p) → outer y (rx p) m (<-wellFounded m)
              ; {y , m} (inj₂ (eq , q)) → subst (λ z → Acc _⊏_ (z , m)) (sym (lim≡ eq)) (inner m (rn q)) }

    nought⊏ : B
    nought⊏ = zeroLim , 0

    least⊏ : ∀ v → v ⊏ nought⊏ → ⊥
    least⊏ _ (inj₁ ())
    least⊏ _ (inj₂ (_ , ()))

    step : B → B
    step (x , n) = x , suc n

    stepped : ∀ v → v ⊏ step v
    stepped (x , n) = inj₂ (refl , ℕₚ.≤-refl)

    next : ∀ {v w} → v ⊏ w → step v ≡ w ⊎ step v ⊏ w
    next (inj₁ p) = inj₂ (inj₁ p)
    next (inj₂ (eq , q)) with m≤n⇒m<n∨m≡n q
    ... | inj₁ far = inj₂ (inj₂ (eq , far))
    ... | inj₂ refl = inj₁ (cong₂ _,_ (lim≡ eq) refl)

    colour : B → Fin 2
    colour (_ , n) = n mod 2

    predecessor : ∀ v → colour v ≡ Fin.zero ⊎ ∃ λ u → step u ≡ v
    predecessor (x , zero) = inj₁ refl
    predecessor (x , suc t) = inj₂ ((x , t) , refl)

    _⊕_ : B → B → B
    (x , n) ⊕ (y , m) = x ⊕ₗ y , n + m

    left : ∀ {v w} u → v ⊏ w → v ⊕ u ⊏ w ⊕ u
    left {x , _} {y , _} (z , k) (inj₁ p) =
      inj₁ (⊕-left (proj₁ (proj₂ x)) (proj₁ (proj₂ y)) (proj₁ (proj₂ z)) p)
    left (z , k) (inj₂ (eq , q)) = inj₂ (cong (_⊕ₙ proj₁ z) eq , +-monoˡ-< k q)

    right : ∀ {v w} u → v ⊏ w → u ⊕ v ⊏ u ⊕ w
    right {x , _} {y , _} (z , k) (inj₁ p) =
      inj₁ (⊕-right (proj₁ (proj₂ z)) (proj₁ (proj₂ x)) (proj₁ (proj₂ y)) p)
    right (z , k) (inj₂ (eq , q)) = inj₂ (cong (proj₁ z ⊕ₙ_) eq , +-monoʳ-< k q)

    tag : B → Fin 2 → B
    tag (x , n) b = x , toℕ b + n * 2

    read-tag : ∀ v b → colour (tag v b) ≡ b
    read-tag (x , n) b = toℕ-injective
      (trans (toℕ-fromℕ< _) (trans ([m+kn]%n≡m%n (toℕ b) n 2) (m<n⇒m%n≡m (toℕ<n b))))

    separate : ∀ {v w} b c → v ⊏ w → tag v b ⊏ tag w c
    separate b c (inj₁ p) = inj₁ p
    separate {_ , n} b c (inj₂ (eq , q)) =
      inj₂ (eq , <-≤-trans (+-monoˡ-< (n * 2) (toℕ<n b)) (+-mono-≤ z≤n (*-monoˡ-≤ 2 q)))

    decodeB : ℕ → B
    decodeB c = check (dec (suc (proj₁ (diagonal c))) (proj₁ (diagonal c))) , proj₂ (diagonal c)

    encodeB : B → ℕ
    encodeB (x , n) = pairCode (enc (proj₁ x)) n

    decodedB : ∀ v → decodeB (encodeB v) ≡ v
    decodedB (x , n) rewrite paired (enc (proj₁ x)) n =
      cong₂ _,_ (trans (cong check (dec-enc (proj₁ x) _ ℕₚ.≤-refl)) (checked x)) refl

    block : Power
    block = record
      { B = B
      ; _⊏_ = _⊏_
      ; _⊏?_ = _⊏?_
      ; irreflexive = λ {v} → irreflexive⊏ {v}
      ; transitive = λ {u} {v} {w} → transitive⊏ {u} {v} {w}
      ; trichotomous = trichotomous
      ; accessible = accessible⊏
      ; nought = nought⊏
      ; least = least⊏
      ; step = step
      ; stepped = stepped
      ; next = λ {v} {w} → next {v} {w}
      ; colour = colour
      ; colourStep = λ v → flipMod (proj₂ v)
      ; predecessor = predecessor
      ; _⊕_ = _⊕_
      ; left = λ {v} {w} → left {v} {w}
      ; right = λ {v} {w} → right {v} {w}
      ; tag = tag
      ; read-tag = read-tag
      ; separate = λ {v} {w} → separate {v} {w}
      ; decode = decodeB
      ; encode = encodeB
      ; decoded = decodedB
      }
