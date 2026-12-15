{-# OPTIONS --safe #-}

-- Every ordinal 0 < α < ε₀ in Cantor normal form, α = ω^(a₁) + ⋯ + ω^(aₘ)
-- with a₁ ≥ ⋯ ≥ aₘ and the exponents themselves normal forms, as a
-- presentation with a normal form: the stack of its exponents from the last
-- summand down, the exponent 0 a singleton and any other a the power block
-- of CnfBlock.
module Shared.Difference.Levels.Epsilon where

open import Shared.Ordinals.Cantor using (Cnf; 𝟎; ω^_+_; Normal; ω^_+_[_]; _≤ᶜ_; exp; O; ⟨_∣_⟩; cnf)
open import Shared.Difference.Levels.Powers using (Kind; one; power)
open import Shared.Difference.Levels.CnfBlock using (module Block)
open import Shared.Difference.Levels.Presentation using (Presentation)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.TreeSwitching as TS
import Shared.Difference.Levels.PXSwitching as PS
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)

kindOf : O → Kind
kindOf ⟨ 𝟎 ∣ _ ⟩ = one
kindOf ⟨ ω^ a + b ∣ _ ⟩ = power (Block.block (ω^ a + b))

open import Shared.Difference.Levels.Stacks kindOf public

-- The exponents from the top: each at most the next.
Sorted : List O → Set
Sorted [] = ⊤
Sorted (e ∷ []) = ⊤
Sorted (e ∷ e′ ∷ T) = cnf e ≤ᶜ cnf e′ × Sorted (e′ ∷ T)

fine : ∀ {T} → Sorted T → Fine T
fine {[]} _ = tt
fine {e ∷ []} _ = tt
fine {e ∷ e′ ∷ T} (le , sorted) = up e e′ le , fine sorted
  where
    up : ∀ e e′ → cnf e ≤ᶜ cnf e′ → Powered (kindOf e) → Powered (kindOf e′)
    up ⟨ ω^ _ + _ ∣ _ ⟩ ⟨ ω^ _ + _ ∣ _ ⟩ _ _ = tt
    up ⟨ ω^ _ + _ ∣ _ ⟩ ⟨ 𝟎 ∣ _ ⟩ (inj₁ ()) _
    up ⟨ ω^ _ + _ ∣ _ ⟩ ⟨ 𝟎 ∣ _ ⟩ (inj₂ ()) _
    up ⟨ 𝟎 ∣ _ ⟩ _ _ ()

-- The exponents of a normal form pushed onto a stack, the last summand on top.
pushed : (c : Cnf) → Normal c → O → List O → List O
pushed 𝟎 _ h T = h ∷ T
pushed (ω^ a + b) (ω^ na + nb [ _ ]) h T = pushed b nb ⟨ a ∣ na ⟩ (h ∷ T)

stackOf : ∀ c n h T → Stack (h ∷ T) → Stack (pushed c n h T)
stackOf 𝟎 _ h T s = s
stackOf (ω^ a + b) (ω^ na + nb [ _ ]) h T s = stackOf b nb ⟨ a ∣ na ⟩ (h ∷ T) (over ⟨ a ∣ na ⟩ s)

sortedOf : ∀ c n h T → Sorted (h ∷ T) → exp c ≤ᶜ cnf h → Sorted (pushed c n h T)
sortedOf 𝟎 _ h T s _ = s
sortedOf (ω^ a + b) (ω^ na + nb [ p ]) h T s le = sortedOf b nb ⟨ a ∣ na ⟩ (h ∷ T) (le , s) p

exponents : ∀ {a b} → Normal (ω^ a + b) → List O
exponents {a} {b} (ω^ na + nb [ _ ]) = pushed b nb ⟨ a ∣ na ⟩ []

stack : ∀ {a b} (n : Normal (ω^ a + b)) → Stack (exponents n)
stack {a} {b} (ω^ na + nb [ _ ]) = stackOf b nb ⟨ a ∣ na ⟩ [] (bottom ⟨ a ∣ na ⟩)

sorted : ∀ {a b} (n : Normal (ω^ a + b)) → Sorted (exponents n)
sorted {a} {b} (ω^ na + nb [ p ]) = sortedOf b nb ⟨ a ∣ na ⟩ [] tt p

-- The ordinal ω^a + b in normal form as a presentation, with its normal form.
presentation : ∀ {a b} → Normal (ω^ a + b) → Presentation
presentation n = stacked (stack n) (fine (sorted n))

normal : ∀ {a b} (n : Normal (ω^ a + b)) → Form.Normal (presentation n)
normal n = normalForm (stack n) (fine (sorted n))

-- Given programs comparing codes and giving slots, the classes are related as at ω.
module WithTrees {a b} (n : Normal (ω^ a + b)) (C : TS.Computed (presentation n) slot) =
  TS.Classes (presentation n) (normal n) C

module WithPX {a b} (n : Normal (ω^ a + b)) (C : PS.Computed (presentation n) slot) =
  PS.Classes (presentation n) (normal n) C
