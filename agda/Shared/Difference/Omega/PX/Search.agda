{-# OPTIONS --safe #-}

-- The search of the forward translation as PX programs: the list of
-- candidates of length at most k, whether every cell of a table names a
-- record of its rank (the conjunction of `recorder` over the cells), and
-- what the switching programs emit before the cells' stages (the union of
-- `prefixer`'s lists). Each is proved to give its Agda counterpart.
module Shared.Difference.Omega.PX.Search where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; _++_; map; filter; cartesianProductWith; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using
  (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁻; ∈-filter⁻; ∈-cartesianProductWith⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _≤?_; _<?_; _≤ᵇ_; _<ᵇ_; s≤s; s≤s⁻¹)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; does)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Stages using
  (truth; append; appender; appends; elements; elements-append; comparer; compares)
open import Shared.Difference.Omega.PX.Codes using
  (Code; Small; small?; size; alphabet; member; leaves; trees; keep; upto)
open import Shared.Difference.Omega.PX.Fixed using (fix)
open import Shared.Difference.Omega.PX.Cells using (fixer; builds; record?; recorder; records;
  prefix; prefixer; prefixes)
open import Shared.Difference.Omega.PX.Backward using (sizer; sizes)
open import Shared.Difference.Omega.PX.Grid using (vector; entry; row; table)
open import Shared.Difference.Omega.PX.Score using (every; every-true; every-from)

private
  infix 1 _↔_
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

listOf : List Tree → Tree
listOf [] = Nil
listOf (x ∷ xs) = x ∙ listOf xs

------------------------------------------------------------------------
-- The candidates: the PX values over the alphabet with at most k pairs.

private
  appended : ∀ xs ys → append (listOf xs) (listOf ys) ≡ listOf (xs ++ ys)
  appended [] ys = refl
  appended (x ∷ xs) ys = cong (x ∙_) (appended xs ys)

  decided : ∀ {P Q : Set} (p : Dec P) (q : Dec Q) → (P → Q) → (Q → P) → does p ≡ does q
  decided (yes _) (yes _) _ _ = refl
  decided (no _) (no _) _ _ = refl
  decided (yes x) (no y) to _ = ⊥-elim (y (to x))
  decided (no x) (yes y) _ from = ⊥-elim (x (from y))

  -- What `size e ≤? suc k` and `size e <? suc (suc k)` decide, in normal form.
  agree : ∀ a b → (a <ᵇ suc b) ≡ (a ≤ᵇ b)
  agree a b = decided (a <? suc b) (a ≤? b) s≤s⁻¹ s≤s

opaque
  pairer : Tree
  pairer = program
    (split (V "arg") "self" "xys"
      (split (V "xys") "x" "ys"
        (split (V "ys") "y" "ys′"
          ((V "x" ⊗ V "y") ⊗ (V "self" ⋆ (V "self" ⊗ (V "x" ⊗ V "ys′"))))
          (K Nil))
        (K Nil))
      (K Nil))

  pairs : ∀ x ys → Gives pairer (pairer ∙ x ∙ listOf ys) (listOf (map (x ∙_) ys))
  pairs x [] = gives (computed refl)
  pairs x (y ∷ ys) = gives $ step refl $ step refl $ step refl $
    pairᵉ (computed refl) (invoke refl refl (pairs x ys))

opaque
  producer : Tree
  producer = program
    (split (V "arg") "self" "xys"
      (split (V "xys") "xs" "ys"
        (split (V "xs") "x" "xs′"
          (K appender ⋆ (K appender ⊗
            ((K pairer ⋆ (K pairer ⊗ (V "x" ⊗ V "ys"))) ⊗ (V "self" ⋆ (V "self" ⊗ (V "xs′" ⊗ V "ys"))))))
          (K Nil))
        (K Nil))
      (K Nil))

  products : ∀ xs ys → Gives producer (producer ∙ listOf xs ∙ listOf ys) (listOf (cartesianProductWith _∙_ xs ys))
  products [] ys = gives (computed refl)
  products (x ∷ xs) ys = subst (Gives producer _) (appended (map (x ∙_) ys) _) $
    gives $ step refl $ step refl $ step refl $
      callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (pairs x ys)) (invoke refl refl (products xs ys))))
        (appends _ _)

opaque
  filterer : Tree
  filterer = program
    (split (V "arg") "self" "mxs"
      (split (V "mxs") "m" "xs"
        (split (V "xs") "x" "xs′"
          (bind "r" (V "self" ⋆ (V "self" ⊗ (V "m" ⊗ V "xs′")))
            (same (K comparer ⋆ (K comparer ⊗ ((K sizer ⋆ (K sizer ⊗ V "x")) ⊗ V "m"))) (K (atom "True"))
              (V "x" ⊗ V "r")
              (V "r")))
          (K Nil))
        (K Nil))
      (K Nil))

  -- The values of at most k + 1 pairs.
  filters : ∀ k xs → Gives filterer (filterer ∙ numeral (suc (suc k)) ∙ listOf xs)
    (listOf (filter (λ e → size e ≤? suc k) xs))
  filters k [] = gives (computed refl)
  filters k (x ∷ xs) with size x ≤ᵇ suc k | agree (size x) (suc k)
  ... | true | eq = gives $ step refl $ step refl $ step refl $ letᵉ (invoke refl refl (filters k xs)) $
    sameᵉ (callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (sizes x)) (computed refl))) (compared eq))
      quoteᵉ (computed refl)
    where
      compared : ∀ {b} → (size x <ᵇ suc (suc k)) ≡ b →
        Gives comparer (comparer ∙ numeral (size x) ∙ numeral (suc (suc k))) (truth b)
      compared refl = compares (size x) (suc (suc k))
  ... | false | eq = gives $ step refl $ step refl $ step refl $ letᵉ (invoke refl refl (filters k xs)) $
    otherᵉ (callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (sizes x)) (computed refl))) (compared eq))
      quoteᵉ (λ ()) (computed refl)
    where
      compared : ∀ {b} → (size x <ᵇ suc (suc k)) ≡ b →
        Gives comparer (comparer ∙ numeral (size x) ∙ numeral (suc (suc k))) (truth b)
      compared refl = compares (size x) (suc (suc k))

opaque
  candidater : Tree
  candidater = program
    (split (V "arg") "self" "n"
      (split (V "n") "_" "k"
        (bind "prev" (V "self" ⋆ (V "self" ⊗ V "k"))
          (K appender ⋆ (K appender ⊗ (K (listOf leaves) ⊗
            (K filterer ⋆ (K filterer ⊗ ((K (atom "S") ⊗ V "n") ⊗
              (K producer ⋆ (K producer ⊗ (V "prev" ⊗ V "prev"))))))))))
        (K (listOf leaves)))
      (K Nil))

  candidates : ∀ k → Gives candidater (candidater ∙ numeral k) (listOf (trees k))
  candidates zero = gives (computed refl)
  candidates (suc k) = subst (Gives candidater _) (appended leaves _) $
    gives $ step refl $ step refl $ letᵉ (invoke refl refl (candidates k)) $
      callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ quoteᵉ
        (callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (computed refl) (invoke refl refl (products (trees k) (trees k)))))
          (filters k _))))
        (appends _ _)

private
  member-in : ∀ {s} ts → s ∈ ts → T (member s ts)
  member-in {s} (t ∷ ts) found with s ≟ˢ t
  ... | yes _ = _
  member-in {s} (t ∷ ts) (here refl) | no ne = ⊥-elim (ne refl)
  member-in {s} (t ∷ ts) (there found) | no _ = member-in ts found

  small-leaf : ∀ t → t ∈ leaves → Small t
  small-leaf t mem with ∈-map⁻ atom mem
  ... | s , inside , refl = member-in alphabet inside

  small-trees : ∀ k t → t ∈ trees k → Small t
  small-trees zero t mem = small-leaf t mem
  small-trees (suc k) t mem with ∈-++⁻ leaves mem
  ... | inj₁ leaf = small-leaf t leaf
  ... | inj₂ more with ∈-cartesianProductWith⁻ _∙_ (trees k) (trees k) (proj₁ (∈-filter⁻ (λ e → size e ≤? suc k) more))
  ...   | x , y , inx , iny , refl = small-trees k x inx , small-trees k y iny

  kept : ∀ xs → (∀ t → t ∈ xs → Small t) → map proj₁ (keep xs) ≡ xs
  kept [] all = refl
  kept (t ∷ ts) all with small? t
  ... | yes _ = cong (t ∷_) (kept ts (λ u mem → all u (there mem)))
  ... | no ne = ⊥-elim (ne (all t (here refl)))

  vectored : ∀ (cs : List Code) → vector (λ i → proj₁ (lookup cs i)) ≡ listOf (map proj₁ cs)
  vectored [] = refl
  vectored (c ∷ cs) = cong (proj₁ c ∙_) (vectored cs)

-- The program lists exactly the candidates the Agda translation tries.
listed : ∀ k → listOf (trees k) ≡ vector (λ i → proj₁ (lookup (upto k) i))
listed k = trans (cong listOf (sym (kept (trees k) (small-trees k)))) (sym (vectored (upto k)))

------------------------------------------------------------------------
-- The cells: whether a cell's stage is a record of its rank, and what the
-- switching program emits before it.

cell : Tree → Tree → Tree → Tree → ℕ × ℕ → Bool
cell p a i j (r , t) = record? p (fix p a i j) r t

before : Tree → Tree → Tree → Tree → ℕ × ℕ → Tree
before p a i j (r , t) = prefix p (fix p a i j) a i j t

gather : ∀ {n} → (Fin n → Tree) → Tree
gather {zero} f = Nil
gather {suc n} f = append (f zero) (gather (λ i → f (suc i)))

gathered : ∀ {n} (f : Fin n → Tree) (E : Tree → Set) →
  Contains E (elements (gather f)) ↔ (∀ i → Contains E (elements (f i)))
gathered {zero} f E = (λ _ ()) , (λ _ _ ())
gathered {suc n} f E = to , from
  where
    split′ : ∀ x → x ∈ elements (gather {suc n} f) →
      x ∈ elements (f zero) ⊎ x ∈ elements (gather (λ i → f (suc i)))
    split′ x mem = ∈-++⁻ (elements (f zero))
      (subst (x ∈_) (elements-append (f zero) (gather (λ i → f (suc i)))) mem)

    to : Contains E (elements (gather {suc n} f)) → ∀ i → Contains E (elements (f i))
    to all zero x mem = all x (subst (x ∈_) (sym (elements-append (f zero) _)) (∈-++⁺ˡ mem))
    to all (suc i) = proj₁ (gathered (λ i → f (suc i)) E)
      (λ x mem → all x (subst (x ∈_) (sym (elements-append (f zero) _)) (∈-++⁺ʳ (elements (f zero)) mem))) i

    from : (∀ i → Contains E (elements (f i))) → Contains E (elements (gather {suc n} f))
    from each x mem with split′ x mem
    ... | inj₁ first = each zero x first
    ... | inj₂ rest = proj₂ (gathered (λ i → f (suc i)) E) (λ i → each (suc i)) x rest

every-cells : ∀ {m n} (h : Fin m → Fin n → Bool) →
  every (λ i → every (h i)) ≡ true ↔ (∀ i j → h i j ≡ true)
every-cells h =
  (λ eq i j → every-from (h i) (every-from (λ i → every (h i)) eq i) j) ,
  (λ all → every-true (λ i → every (h i)) (λ i → every-true (h i) (all i)))

opaque
  rowChecker : Tree
  rowChecker = program
    (split (V "arg") "self" "x"
      (split (V "x") "pai" "y"
        (split (V "y") "cs" "row"
          (split (V "cs") "cj" "cs′"
            (split (V "row") "en" "row′"
              (split (V "pai") "p" "ai"
                (split (V "ai") "a" "i"
                  (bind "e" (K fixer ⋆ (V "p" ⊗ (V "a" ⊗ (V "i" ⊗ (V "cj" ⊗ K Nil)))))
                    (same (K recorder ⋆ ((V "p" ⊗ V "e") ⊗ V "en")) (K (atom "True"))
                      (V "self" ⋆ (V "self" ⊗ (V "pai" ⊗ (V "cs′" ⊗ V "row′"))))
                      (K (atom "False"))))
                  (K Nil))
                (K Nil))
              (K Nil))
            (K (atom "True")))
          (K Nil))
        (K Nil))
      (K Nil))

  rowChecks : ∀ {n} p a i (c : Fin n → Tree) (f : Fin n → ℕ × ℕ) →
    Gives rowChecker (rowChecker ∙ (p ∙ a ∙ i) ∙ vector c ∙ row f) (truth (every (λ j → cell p a i (c j) (f j))))
  rowChecks {zero} p a i c f = gives (computed refl)
  rowChecks {suc n} p a i c f
    with record? p (fix p a i (c zero)) (proj₁ (f zero)) (proj₂ (f zero))
       | records p (fix p a i (c zero)) (proj₁ (f zero)) (proj₂ (f zero))
  ... | true | r = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (builds p a i (c zero))) $
    sameᵉ (invoke refl refl r) quoteᵉ (invoke refl refl (rowChecks p a i (λ j → c (suc j)) (λ j → f (suc j))))
  ... | false | r = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (builds p a i (c zero))) $
    otherᵉ (invoke refl refl r) quoteᵉ (λ ()) quoteᵉ

opaque
  tableChecker : Tree
  tableChecker = program
    (split (V "arg") "self" "x"
      (split (V "x") "pa" "y"
        (split (V "y") "rs" "z"
          (split (V "z") "cs" "rows"
            (split (V "rs") "ri" "rs′"
              (split (V "rows") "row" "rows′"
                (split (V "pa") "p" "a"
                  (same (K rowChecker ⋆ (K rowChecker ⊗ ((V "p" ⊗ (V "a" ⊗ V "ri")) ⊗ (V "cs" ⊗ V "row"))))
                    (K (atom "True"))
                    (V "self" ⋆ (V "self" ⊗ (V "pa" ⊗ (V "rs′" ⊗ (V "cs" ⊗ V "rows′")))))
                    (K (atom "False")))
                  (K Nil))
                (K Nil))
              (K (atom "True")))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  -- Every cell of the table names a record of its rank.
  tableChecks : ∀ {m n} p a (r : Fin m → Tree) (c : Fin n → Tree) (G : Fin m → Fin n → ℕ × ℕ) →
    Gives tableChecker (tableChecker ∙ (p ∙ a) ∙ vector r ∙ vector c ∙ table G)
      (truth (every (λ i → every (λ j → cell p a (r i) (c j) (G i j)))))
  tableChecks {zero} p a r c G = gives (computed refl)
  tableChecks {suc m} p a r c G
    with every (λ j → cell p a (r zero) (c j) (G zero j)) | rowChecks p a (r zero) c (G zero)
  ... | true | k = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    sameᵉ (invoke refl refl k) quoteᵉ (invoke refl refl (tableChecks p a (λ i → r (suc i)) c (λ i → G (suc i))))
  ... | false | k = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl k) quoteᵉ (λ ()) quoteᵉ

opaque
  rowLister : Tree
  rowLister = program
    (split (V "arg") "self" "x"
      (split (V "x") "pai" "y"
        (split (V "y") "cs" "row"
          (split (V "cs") "cj" "cs′"
            (split (V "row") "en" "row′"
              (split (V "pai") "p" "ai"
                (split (V "ai") "a" "i"
                  (bind "e" (K fixer ⋆ (V "p" ⊗ (V "a" ⊗ (V "i" ⊗ (V "cj" ⊗ K Nil)))))
                    (split (V "en") "r" "t"
                      (K appender ⋆ (K appender ⊗
                        ((K prefixer ⋆ (K prefixer ⊗ ((V "p" ⊗ V "e") ⊗ ((V "a" ⊗ (V "i" ⊗ V "cj")) ⊗ V "t"))))
                          ⊗ (V "self" ⋆ (V "self" ⊗ (V "pai" ⊗ (V "cs′" ⊗ V "row′")))))))
                      (K Nil)))
                  (K Nil))
                (K Nil))
              (K Nil))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  rowLists : ∀ {n} p a i (c : Fin n → Tree) (f : Fin n → ℕ × ℕ) →
    Gives rowLister (rowLister ∙ (p ∙ a ∙ i) ∙ vector c ∙ row f) (gather (λ j → before p a i (c j) (f j)))
  rowLists {zero} p a i c f = gives (computed refl)
  rowLists {suc n} p a i c f = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ letᵉ (invoke refl refl (builds p a i (c zero))) $ step refl $
    callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ
      (invoke refl refl (prefixes p (fix p a i (c zero)) a i (c zero) (proj₂ (f zero))))
      (invoke refl refl (rowLists p a i (λ j → c (suc j)) (λ j → f (suc j))))))
      (appends _ _)

opaque
  tableLister : Tree
  tableLister = program
    (split (V "arg") "self" "x"
      (split (V "x") "pa" "y"
        (split (V "y") "rs" "z"
          (split (V "z") "cs" "rows"
            (split (V "rs") "ri" "rs′"
              (split (V "rows") "row" "rows′"
                (split (V "pa") "p" "a"
                  (K appender ⋆ (K appender ⊗
                    ((K rowLister ⋆ (K rowLister ⊗ ((V "p" ⊗ (V "a" ⊗ V "ri")) ⊗ (V "cs" ⊗ V "row"))))
                      ⊗ (V "self" ⋆ (V "self" ⊗ (V "pa" ⊗ (V "rs′" ⊗ (V "cs" ⊗ V "rows′"))))))))
                  (K Nil))
                (K Nil))
              (K Nil))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  -- What the switching programs of the table's cells emit before the cells' stages.
  tableLists : ∀ {m n} p a (r : Fin m → Tree) (c : Fin n → Tree) (G : Fin m → Fin n → ℕ × ℕ) →
    Gives tableLister (tableLister ∙ (p ∙ a) ∙ vector r ∙ vector c ∙ table G)
      (gather (λ i → gather (λ j → before p a (r i) (c j) (G i j))))
  tableLists {zero} p a r c G = gives (computed refl)
  tableLists {suc m} p a r c G = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ step refl $
    callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (rowLists p a (r zero) c (G zero)))
      (invoke refl refl (tableLists p a (λ i → r (suc i)) c (λ i → G (suc i))))))
      (appends _ _)
