{-# OPTIONS --safe #-}

-- The decoded switching procedure as one PX program, for every presentation
-- whose decoding is total and whose order and slots are computed by PX
-- programs on codes. At the numeral n the program rebuilds its own code,
-- keeps with the comparison program the least code its test has reported for
-- that code by stage n, computes the slot of that code, picks the source at
-- that slot from the list of sources, and returns its history to stage n.
module Shared.Difference.Levels.PXSwitching where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (Maybe; just; nothing; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary using (does; yes; no)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator using (ev; sound; evaluates)
open import Shared.Difference.Omega.PX.Interpreter using (interpreter; case; none; opt)
open import Shared.Difference.Omega.PX.Codes using (Small; small?; Code)
open import Shared.Difference.Omega.PX.Stages
open import Shared.Difference.Omega.PX.Complexity using (picker; picks; nth)
open import Shared.Difference.Omega.PX.Numbering as Numbering using (numbering; module C)
open import Shared.Difference.Omega.Classes numbering using (Space)
open import Shared.Difference.Levels.Presentation using (Presentation)
open import Shared.Difference.Levels.Classes numbering using (module At)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.Decoded as Decoded
import Shared.Difference.Levels.Tracking as Tracking

-- A presentation whose decoding is total and whose order and slots are
-- computed by PX programs on numerals.
record Computed (P : Presentation) {m : ℕ} (slot : Presentation.Rank P → Fin m) : Set where
  open Presentation P
  field
    point : ℕ → Rank
    decodes : ∀ c → decode c ≡ just (point c)
    lt sl : Tree
    small-lt : Small lt
    small-sl : Small sl
    ordered : ∀ c d → Gives lt (numeral c ∙ numeral d) (truth (does (point c <? point d)))
    slotted : ∀ c → Gives sl (numeral c) (numeral (toℕ (slot (point c))))

-- The least of two optional codes under a comparison.
betterWith : (ℕ → ℕ → Bool) → Maybe ℕ → Maybe ℕ → Maybe ℕ
betterWith less old nothing = old
betterWith less nothing (just c) = just c
betterWith less (just o) (just c) = if less c o then just c else just o

bestWith : (ℕ → ℕ → Bool) → Tree → Tree → ℕ → Maybe ℕ
bestWith less p e zero = nothing
bestWith less p e (suc k) = betterWith less (bestWith less p e k) (report p e k)

-- 0 for no code, one more than its slot otherwise.
index : (ℕ → ℕ) → Maybe ℕ → ℕ
index slotN nothing = 0
index slotN (just c) = suc (slotN c)

opaque
  improverBy : Tree
  improverBy = program
    (split (V "arg") "lt" "on"
      (split (V "on") "old" "new"
        (split (V "new") "q" "_"
          (split (V "old") "r" "_"
            (same (V "lt" ⋆ (V "q" ⊗ V "r")) (K (atom "True")) (V "new") (V "old"))
            (V "new"))
          (V "old"))
        (K Nil))
      (K Nil))

  improvesBy : ∀ lt less → (∀ c d → Gives lt (numeral c ∙ numeral d) (truth (less c d))) →
    ∀ old new → Gives improverBy (lt ∙ rank old ∙ rank new) (rank (betterWith less old new))
  improvesBy lt less spec old nothing = gives (computed refl)
  improvesBy lt less spec nothing (just q) = gives (computed refl)
  improvesBy lt less spec (just r) (just q) with less q r | spec q r
  ... | true | g = gives $ step refl $ step refl $ step refl $ step refl $
    sameᵉ (invoke refl refl g) quoteᵉ (computed refl)
  ... | false | g = gives $ step refl $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl g) quoteᵉ (λ ()) (computed refl)

opaque
  rankerBy : Tree
  rankerBy = program
    (split (V "arg") "self" "rest"
      (split (V "rest") "lt" "pen"
        (split (V "pen") "p" "en"
          (split (V "en") "e" "n"
            (split (V "n") "_" "m"
              (K improverBy ⋆ (V "lt" ⊗ ((V "self" ⋆ (V "self" ⊗ (V "lt" ⊗ (V "p" ⊗ (V "e" ⊗ V "m")))))
                ⊗ (K reporter ⋆ (V "p" ⊗ (V "e" ⊗ V "m"))))))
              (K Nil))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  ranksBy : ∀ lt less → (∀ c d → Gives lt (numeral c ∙ numeral d) (truth (less c d))) →
    ∀ p e n → Gives rankerBy (rankerBy ∙ lt ∙ p ∙ e ∙ numeral n) (rank (bestWith less p e n))
  ranksBy lt less spec p e zero = gives (computed refl)
  ranksBy lt less spec p e (suc n) = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    callᵉ quoteᵉ (pairᵉ (computed refl) (pairᵉ (invoke refl refl (ranksBy lt less spec p e n))
      (invoke refl refl (reports p e n))))
      (improvesBy lt less spec _ _)

opaque
  indexer : Tree
  indexer = program
    (split (V "arg") "sl" "b"
      (split (V "b") "c" "_" (K (atom "S") ⊗ (V "sl" ⋆ V "c")) (K Zero))
      (K Nil))

  indexes : ∀ sl slotN → (∀ c → Gives sl (numeral c) (numeral (slotN c))) →
    ∀ m → Gives indexer (sl ∙ rank m) (numeral (index slotN m))
  indexes sl slotN spec nothing = gives (computed refl)
  indexes sl slotN spec (just c) = gives $ step refl $ step refl $
    pairᵉ quoteᵉ (invoke refl refl (spec c))

-- In scope: the numeral, the builder, the comparison, the slot, the test and the list of sources.
switchingBy : Px
switchingBy =
  bind "e" (V "D" ⋆ V "D")
    (bind "b" (K rankerBy ⋆ (K rankerBy ⊗ (V "lt" ⊗ (V "p" ⊗ (V "e" ⊗ V "n")))))
      (bind "j" (K indexer ⋆ (V "sl" ⊗ V "b"))
        (bind "r" (K picker ⋆ (K picker ⊗ (V "ts" ⊗ V "j")))
          (split (V "r") "c" "_" (K historian ⋆ (K historian ⊗ (V "c" ⊗ V "n"))) (K Nil)))))

parametersBy : Tree → Tree → Tree → Tree → Tree
parametersBy lt sl p ts = lt ∙ sl ∙ p ∙ ts ∙ Nil

opaque
  bodyBy : Tree
  bodyBy = compile ("n" ∷ "D" ∷ "lt" ∷ "sl" ∷ "p" ∷ "ts" ∷ []) switchingBy

  makerBy : Tree
  makerBy = compile ("x" ∷ "lt" ∷ "sl" ∷ "p" ∷ "ts" ∷ [])
    (K (atom "Clo") ⊗ ((V "x" ⊗ (V "lt" ⊗ (V "sl" ⊗ (V "p" ⊗ (V "ts" ⊗ K Nil))))) ⊗ (K bodyBy ⊗ K Nil)))

  builderBy : Tree → Tree → Tree → Tree → Tree
  builderBy lt sl p ts = Clo (parametersBy lt sl p ts) makerBy

  fixBy : Tree → Tree → Tree → Tree → Tree
  fixBy lt sl p ts = Clo (builderBy lt sl p ts ∙ parametersBy lt sl p ts) bodyBy

  fixesBy : ∀ lt sl less slotN → (∀ c d → Gives lt (numeral c ∙ numeral d) (truth (less c d))) →
    (∀ c → Gives sl (numeral c) (numeral (slotN c))) →
    ∀ p ts n c → let e = fixBy lt sl p ts in
    nth ts (index slotN (bestWith less p e n)) ≡ just c → Gives e (numeral n) (history c n)
  fixesBy lt sl less slotN spec spec′ p ts n c found = gives $ letᵉ (computedAt 1 refl) $
    letᵉ (invoke refl refl (ranksBy lt less spec p _ n)) $
    letᵉ (invoke refl refl (indexes sl slotN spec′ _)) $
    letᵉ (invoke refl refl picked) $ step refl $ invoke refl refl (histories c n)
    where
      picked : Gives picker (picker ∙ ts ∙ numeral (index slotN (bestWith less p (fixBy lt sl p ts) n))) (c ∙ Nil)
      picked = subst (λ x → Gives picker (picker ∙ ts ∙ numeral (index slotN (bestWith less p (fixBy lt sl p ts) n)))
        (opt x)) found (picks ts _)

private
  opaque
    unfolding fixBy bodyBy makerBy builderBy rankerBy improverBy indexer picker interpreter case none
      unpairer appender stager historian reader reporter

    smallBy : ∀ {lt sl p ts} → Small lt → Small sl → Small p → Small ts → Small (fixBy lt sl p ts)
    smallBy {lt} {sl} {p} {ts} slt ssl sp sts = _ ,
      ((_ , (ps , (toWitness {a? = small? makerBy} _ , _))) , ps) ,
      (toWitness {a? = small? bodyBy} _ , _)
      where
        ps : Small (parametersBy lt sl p ts)
        ps = slt , ssl , sp , sts , _

-- The sources as a PX list.
sources : ∀ {k} → (Fin k → Tree) → Tree
sources {zero} f = Nil
sources {suc k} f = f zero ∙ sources (λ i → f (suc i))

small-sources : ∀ {k} (f : Fin k → Code) → Small (sources (λ i → proj₁ (f i)))
small-sources {zero} f = _
small-sources {suc k} f = proj₂ (f zero) , small-sources (λ i → f (suc i))

nth-sources : ∀ {k} (f : Fin k → Tree) i → nth (sources f) (toℕ i) ≡ just (f i)
nth-sources f zero = refl
nth-sources f (suc i) = nth-sources (λ j → f (suc j)) i

module By (P : Presentation) {m : ℕ} {slot : Presentation.Rank P → Fin m} (Cp : Computed P slot) where
  open Presentation P
  open Computed Cp
  open Tracking numbering P using (slotOf)
  module D = Decoded numbering P

  less : ℕ → ℕ → Bool
  less c d = does (point c <? point d)

  slotN : ℕ → ℕ
  slotN c = toℕ (slot (point c))

  private
    read-point : ∀ r → At.reading P r ≡ map point r
    read-point nothing = refl
    read-point (just c) = decodes c

    mapped : ∀ o n → map point (betterWith less o n) ≡ D.better (map point o) (map point n)
    mapped o nothing = refl
    mapped nothing (just c) = refl
    mapped (just o) (just c) with point c <? point o
    ... | yes _ = refl
    ... | no _ = refl

    indexed : ∀ b → index slotN b ≡ toℕ (slotOf slot (map point b))
    indexed nothing = refl
    indexed (just c) = refl

  agrees : ∀ p e s → map point (bestWith less (proj₁ p) (proj₁ e) s) ≡ D.least p e s
  agrees p e zero = refl
  agrees p e (suc s) = trans (mapped (bestWith less (proj₁ p) (proj₁ e) s) (report (proj₁ p) (proj₁ e) s))
    (cong₂ D.better (agrees p e s) (sym (read-point (report (proj₁ p) (proj₁ e) s))))

  fixᶜ : Code → (Fin (suc m) → Code) → Code
  fixᶜ (p , sp) τ = fixBy lt sl p (sources (λ i → proj₁ (τ i))) ,
    smallBy small-lt small-sl sp (small-sources τ)

  fixedᶜ : ∀ p τ x → let e = fixᶜ p τ in
    (C.W e x → ∃ λ s → x ∈ C.history (τ (slotOf slot (D.least p e s))) s) ×
    ((∃ λ s → x ∈ C.history (τ (slotOf slot (D.least p e s))) s) → C.W e x)
  fixedᶜ p τ x = to , from
    where
      e = fixᶜ p τ
      ts = sources (λ i → proj₁ (τ i))
      slotAt : ℕ → Fin (suc m)
      slotAt n = slotOf slot (D.least p e n)

      found : ∀ n → nth ts (index slotN (bestWith less (proj₁ p) (proj₁ e) n)) ≡ just (proj₁ (τ (slotAt n)))
      found n = trans (cong (nth ts) (trans (indexed (bestWith less (proj₁ p) (proj₁ e) n))
        (cong (λ b → toℕ (slotOf slot b)) (agrees p e n))))
        (nth-sources (λ i → proj₁ (τ i)) (slotAt n))

      gives-at : ∀ n → Gives (proj₁ e) (numeral n) (history (proj₁ (τ (slotAt n))) n)
      gives-at n = fixesBy lt sl less slotN ordered slotted (proj₁ p) ts n _ (found n)

      within : ∀ n d y → y ∈ elements (batch (run d (proj₁ e) (numeral n))) →
        ∃ λ n → y ∈ C.history (τ (slotAt n)) n
      within n d y seen with run d (proj₁ e) (numeral n) in ran | seen
      ... | just v | member rewrite unique (numeral d , sound d Nil _ ran) (gives-at n) =
        n , subst (y ∈_) (trans (elements-history (proj₁ (τ (slotAt n))) n) (sym (Numbering.histories (τ (slotAt n)) n)))
          member

      to : C.W e x → ∃ λ s → x ∈ C.history (τ (slotAt s)) s
      to (s , seen) with Read.appears (proj₁ e) x (s , subst (x ∈_) (Numbering.histories e s) seen)
      ... | s′ , member with diagonal s′ | member
      ...   | n , d | inside = within n d x inside

      from : (∃ λ s → x ∈ C.history (τ (slotAt s)) s) → C.W e x
      from (n , mem) with gives-at n
      ... | _ , run′ with evaluates run′
      ...   | d , value with reached n d
      ...     | s , here′ = suc s , subst (x ∈_) (sym (Numbering.histories e (suc s)))
        (∈-++⁺ˡ (subst (λ k → x ∈ elements (stageAt (proj₁ e) k)) (sym here′) inside))
        where
          inside : x ∈ elements (stageAt (proj₁ e) (n , d))
          inside rewrite value = subst (x ∈_)
            (sym (trans (elements-history (proj₁ (τ (slotAt n))) n) (sym (Numbering.histories (τ (slotAt n)) n)))) mem

  switching : D.Switching slot
  switching = record { fix = fixᶜ ; fixed = fixedᶜ }

-- At every presentation with a normal form whose order and slots PX
-- programs compute, the classes of Classes for PX programs.
module Classes (P : Presentation) (F : Form.Normal P) (Cp : Computed P (Form.Normal.slot F)) =
  Decoded.Classes numbering P F (By.switching P Cp)
