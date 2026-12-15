{-# OPTIONS --safe #-}

-- The forward translation as a PX program. The family computed from a test
-- p, given a program m for finite intersections of basic opens, reads its
-- input [k, q, i] as follows: i holds a candidate a, a table of ranks and
-- stages for the pairs of candidates of length at most k, and an index j.
-- When every cell of the table is a record of its rank of the switching
-- program of a and the cell's pair, and the score of the table is q, it runs
-- m on what those programs emit before the cells' stages and on j; otherwise
-- it has no value. A PX program computes the family's code from p.
module Shared.Difference.Omega.PX.Forward where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.List using ([]; _∷_; lookup)
open import Data.Nat using (ℕ; zero; suc) renaming (_≟_ to _≟ℕ_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Evaluation.Evaluation using
  (app; quote′; var-here; var-there; let′; split-pair; split-atom)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes using (Code; Small; small?; upto)
open import Shared.Difference.Omega.PX.Stages using (unpairer; unpairs)
open import Shared.Difference.Omega.PX.Grid using (vector; table; untable; pick; picker; picks; picked;
  picked-from; tabler; tables)
open import Shared.Difference.Omega.PX.Score using (every; score; scorer; scores)
open import Shared.Difference.Omega.PX.Search using (cell; before; gather; candidater; candidates;
  listed; tableChecker; tableChecks; tableLister; tableLists)
open import Shared.Difference.Omega.PX.Transfer using (called)

private
  infix 1 _↔_
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

  numeral-injective : ∀ q r → numeral q ≡ numeral r → q ≡ r
  numeral-injective zero zero _ = refl
  numeral-injective (suc q) (suc r) eq = cong suc (numeral-injective q r (cong tail eq))
    where
      tail : Tree → Tree
      tail (_ ∙ y) = y
      tail t = t
  numeral-injective zero (suc r) ()
  numeral-injective (suc q) zero ()

-- The certificate read off i: a candidate's slot, a table, and the rest.
slot layout rest : ℕ → ℕ
slot i = proj₁ (diagonal (proj₁ (diagonal i)))
layout i = proj₂ (diagonal (proj₁ (diagonal i)))
rest i = proj₂ (diagonal i)

-- Every cell of G is a record of its rank, for the candidate a and the list c.
checks : ∀ {n} → Tree → Tree → (Fin n → Tree) → (Fin n → Fin n → ℕ × ℕ) → Bool
checks p a c G = every (λ i → every (λ j → cell p a (c i) (c j) (G i j)))

-- What the switching programs of G's cells emit before the cells' stages.
demands : ∀ {n} → Tree → Tree → (Fin n → Tree) → (Fin n → Fin n → ℕ × ℕ) → Tree
demands p a c G = gather (λ i → gather (λ j → before p a (c i) (c j) (G i j)))

decide : ∀ {n} → Tree → (Fin n → Tree) → ℕ → Tree → (Fin n → Fin n → ℕ × ℕ) → ℕ → Tree
decide p c q (atom _) G j = Nil
decide p c q (a ∙ _) G j with checks p a c G | score G ≟ℕ q
... | true | yes _ = demands p a c G ∙ numeral j
... | true | no _ = Nil
... | false | _ = Nil

-- What the chooser gives for the test p, the candidates c, the rank q and i.
choose : ∀ {n} → Tree → (Fin n → Tree) → ℕ → ℕ → Tree
choose {n} p c q i = decide p c q (pick c (slot i)) (untable n n (layout i)) (rest i)

opaque
  chooser : Tree
  chooser = program
    (split (V "arg") "p" "x1"
      (split (V "x1") "cs" "x2"
        (split (V "x2") "q" "i"
          (bind "xj" (K unpairer ⋆ (K unpairer ⊗ V "i"))
            (split (V "xj") "x" "j"
              (bind "ag" (K unpairer ⋆ (K unpairer ⊗ V "x"))
                (split (V "ag") "a" "g"
                  (bind "pk" (K picker ⋆ (K picker ⊗ (V "cs" ⊗ V "a")))
                    (split (V "pk") "ca" "_"
                      (bind "G" (K tabler ⋆ (K tabler ⊗ (V "cs" ⊗ (V "cs" ⊗ V "g"))))
                        (same (K tableChecker ⋆ (K tableChecker ⊗ ((V "p" ⊗ V "ca") ⊗ (V "cs" ⊗ (V "cs" ⊗ V "G")))))
                          (K (atom "True"))
                          (same (K scorer ⋆ V "G") (V "q")
                            ((K tableLister ⋆ (K tableLister ⊗
                              ((V "p" ⊗ V "ca") ⊗ (V "cs" ⊗ (V "cs" ⊗ V "G"))))) ⊗ V "j")
                            (K Nil))
                          (K Nil)))
                      (K Nil)))
                  (K Nil)))
              (K Nil)))
          (K Nil))
        (K Nil))
      (K Nil))

  chooses : ∀ {n} p (c : Fin n → Tree) q i →
    Gives chooser (p ∙ vector c ∙ numeral q ∙ numeral i) (choose p c q i)
  chooses {n} p c q i with pick c (slot i) | picks c (slot i)
  ... | atom _ | k = gives $ step refl $ step refl $ step refl $ letᵉ (invoke refl refl (unpairs i)) $ step refl $
    letᵉ (invoke refl refl (unpairs (proj₁ (diagonal i)))) $ step refl $ letᵉ (invoke refl refl k) $ computed refl
  ... | ca ∙ _ | k with checks p ca c (untable n n (layout i)) | tableChecks p ca c c (untable n n (layout i))
                     | score (untable n n (layout i)) ≟ℕ q
  ...   | true | t | yes refl = gives $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs i)) $ step refl $
    letᵉ (invoke refl refl (unpairs (proj₁ (diagonal i)))) $ step refl $ letᵉ (invoke refl refl k) $ step refl $
    letᵉ (invoke refl refl (tables c c (layout i))) $ sameᵉ (invoke refl refl t) quoteᵉ $
    sameᵉ (invoke refl refl (scores (untable n n (layout i)))) (computed refl) $
    pairᵉ (invoke refl refl (tableLists p ca c c (untable n n (layout i)))) (computed refl)
  ...   | true | t | no differ = gives $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs i)) $ step refl $
    letᵉ (invoke refl refl (unpairs (proj₁ (diagonal i)))) $ step refl $ letᵉ (invoke refl refl k) $ step refl $
    letᵉ (invoke refl refl (tables c c (layout i))) $ sameᵉ (invoke refl refl t) quoteᵉ $
    otherᵉ (invoke refl refl (scores (untable n n (layout i)))) (computed refl)
      (λ eq → differ (numeral-injective _ _ eq)) quoteᵉ
  ...   | false | t | _ = gives $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs i)) $ step refl $
    letᵉ (invoke refl refl (unpairs (proj₁ (diagonal i)))) $ step refl $ letᵉ (invoke refl refl k) $ step refl $
    letᵉ (invoke refl refl (tables c c (layout i))) $ otherᵉ (invoke refl refl t) quoteᵉ (λ ()) quoteᵉ

-- The same with the candidates of length at most k.
plan : Tree → ℕ → ℕ → ℕ → Tree
plan p k q i = choose p (λ a → proj₁ (lookup (upto k) a)) q i

opaque
  planner : Tree
  planner = program
    (split (V "arg") "p" "x1"
      (split (V "x1") "k" "x2"
        (bind "cs" (K candidater ⋆ (K candidater ⊗ V "k"))
          (K chooser ⋆ (V "p" ⊗ (V "cs" ⊗ V "x2"))))
        (K Nil))
      (K Nil))

  plans : ∀ p k q i → Gives planner (p ∙ numeral k ∙ numeral q ∙ numeral i) (plan p k q i)
  plans p k q i = gives $ step refl $ step refl $
    letᵉ (invoke refl refl (subst (Gives candidater (candidater ∙ numeral k)) (listed k) (candidates k))) $
    invoke refl refl (chooses p (λ a → proj₁ (lookup (upto k) a)) q i)

opaque
  family : Tree
  family = compile ("arg" ∷ "p" ∷ "m" ∷ [])
    (split (V "arg") "k" "x1"
      (split (V "x1") "q" "x2"
        (split (V "x2") "i" "_"
          (bind "plan" (K planner ⋆ (V "p" ⊗ (V "k" ⊗ (V "q" ⊗ V "i"))))
            (split (V "plan") "F" "j"
              (V "m" ⋆ (V "F" ⊗ (V "j" ⊗ K Nil)))
              (K Nil ⋆ K Nil)))
          (K Nil))
        (K Nil))
      (K Nil))

-- The family of the test p, with m computing finite intersections.
forward : Tree → Tree → Tree
forward m p = Clo (p ∙ m ∙ Nil) family

-- The map from the test's code to the family's code is a PX program.
forwarder : Tree → Tree
forwarder m = program (K (atom "Clo") ⊗ ((V "arg" ⊗ (K m ⊗ K Nil)) ⊗ (K family ⊗ K Nil)))

forwarding : ∀ m p → Gives (forwarder m) p (forward m p)
forwarding m p = gives (computed refl)

opaque
  unfolding family

  -- The family gives v on [k, q, i] exactly when the chooser accepts what i
  -- holds and m gives v on the demands and the rest of i.
  runs : ∀ m p k q i v → Gives (forward m p) (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v ↔
    (∃ λ F → ∃ λ y → plan p k q i ≡ F ∙ y × Gives m (F ∙ y ∙ Nil) v)
  runs m p k q i v = to , from
    where
      to : Gives (forward m p) (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v →
        ∃ λ F → ∃ λ y → plan p k q i ≡ F ∙ y × Gives m (F ∙ y ∙ Nil) v
      to (_ , app quote′ quote′ (split-pair var-here (split-pair (var-there var-here)
            (split-pair (var-there var-here) (let′ dp (split-pair var-here dm)))))) =
        _ , _ , sym (unique (called (_ , dp) quoteᵉ (computed refl)) (plans p k q i)) ,
        called (_ , dm) (computed refl) (computed refl)
      to (_ , app quote′ quote′ (split-pair var-here (split-pair (var-there var-here)
            (split-pair (var-there var-here) (let′ dp (split-atom var-here _ (app () _ _)))))))
      to (_ , app quote′ quote′ (split-atom var-here atomic _)) = ⊥-elim (atomic _ _ refl)
      to (_ , app quote′ quote′ (split-pair var-here (split-atom (var-there var-here) atomic _))) =
        ⊥-elim (atomic _ _ refl)
      to (_ , app quote′ quote′ (split-pair var-here (split-pair (var-there var-here)
            (split-atom (var-there var-here) atomic _)))) = ⊥-elim (atomic _ _ refl)

      from : (∃ λ F → ∃ λ y → plan p k q i ≡ F ∙ y × Gives m (F ∙ y ∙ Nil) v) →
        Gives (forward m p) (numeral k ∙ numeral q ∙ numeral i ∙ Nil) v
      from (F , y , eq , gm) = gives $ step refl $ step refl $ step refl $
        letᵉ (invoke refl refl (subst (Gives planner _) eq (plans p k q i))) $ step refl $
        callᵉ (computed refl) (computed refl) gm

-- What the chooser accepts.
decided : ∀ {n} p (c : Fin n → Tree) q pk G j {F y} → decide p c q pk G j ≡ F ∙ y →
  ∃ λ a → ∃ λ r → pk ≡ a ∙ r × checks p a c G ≡ true × score G ≡ q × F ≡ demands p a c G × y ≡ numeral j
decided p c q (atom _) G j ()
decided p c q (a ∙ r) G j eq with checks p a c G in ok | score G ≟ℕ q
decided p c q (a ∙ r) G j refl | true | yes s = a , r , refl , ok , s , refl , refl
decided p c q (a ∙ r) G j () | true | no _
decided p c q (a ∙ r) G j () | false | _

chosen : ∀ {n} p (c : Fin n → Tree) q i {F y} → choose p c q i ≡ F ∙ y →
  ∃ λ a → checks p (c a) c (untable n n (layout i)) ≡ true × score (untable n n (layout i)) ≡ q ×
    F ≡ demands p (c a) c (untable n n (layout i)) × y ≡ numeral (rest i)
chosen {n} p c q i eq with decided p c q (pick c (slot i)) (untable n n (layout i)) (rest i) eq
... | ca , r , at , ok , s , isF , isy with picked-from c (slot i) at
...   | a , refl = a , ok , s , isF , isy

choosing : ∀ {n} p (c : Fin n → Tree) q a g j i x → diagonal i ≡ (x , j) → diagonal x ≡ (toℕ a , g) →
  checks p (c a) c (untable n n g) ≡ true → score (untable n n g) ≡ q →
  choose p c q i ≡ demands p (c a) c (untable n n g) ∙ numeral j
choosing {n} p c q a g j i x di dx ok s
  rewrite di | dx | picked c a with checks p (c a) c (untable n n g) | score (untable n n g) ≟ℕ q
... | true | yes _ = refl
... | true | no ne = ⊥-elim (ne s)
choosing {n} p c q a g j i x di dx () s | false | _

-- Every atom of the family is in the stock.
open import Shared.Difference.Omega.PX.Stages using (appender; stager; historian; reader; reporter;
  comparer; improver; ranker; evener; selector)
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; case; none)
open import Shared.Difference.Omega.PX.Backward using (adder; sizer)
open import Shared.Difference.Omega.PX.Fixed using (fix; body; maker; builder)
open import Shared.Difference.Omega.PX.Cells using (fixer; recorder; prefixer)
open import Shared.Difference.Omega.PX.Search using (pairer; producer; filterer; rowChecker; rowLister)
open import Shared.Difference.Omega.PX.Grid using (rower)
open import Shared.Difference.Omega.PX.Score using (tableSummer; rowSummer; tableOdder; rowOdder)

opaque
  unfolding family planner chooser candidater pairer producer filterer tableChecker rowChecker
    tableLister rowLister tabler rower picker scorer tableSummer rowSummer tableOdder rowOdder
    fixer recorder prefixer fix body maker builder unpairer appender stager historian reader
    reporter comparer improver ranker evener selector interpreter case none adder sizer

  small-forward : ∀ {m p} → Small m → Small p → Small (forward m p)
  small-forward sm sp = _ , ((sp , sm , _) , (toWitness {a? = small? family} _ , _))

forwardᶜ : Code → Code → Code
forwardᶜ m p = forward (proj₁ m) (proj₁ p) , small-forward {proj₁ m} {proj₁ p} (proj₂ m) (proj₂ p)
