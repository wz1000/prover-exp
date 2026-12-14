{-# OPTIONS --safe #-}

module Markov.Accessibility.Conservation where

open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Walk using (Stops; walk)
open import Shared.Agreement.Accessibility using (graphInduction)
open import Shared.Evaluation.Certificate
open import Shared.Evaluation.Evaluation using (Evalᵣ)
open import Shared.Kernel.Rules using (impI)
open import Shared.Kernel.Step using (check-derives; checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Model using (Env; ⟦_⟧; ⟦_⟧ᵗ; _▹_; embed-sem)
open import Markov.Accessibility.Independence using (Proves)
open import Markov.Accessibility.Induction using (module Interpretation)
open import Markov.Accessibility.Termination using (formation; walk-from-proof)
open import Markov.Kernel.Discharge using (extend)
open import Markov.Kernel.Results using (Goal; result; each; given; some; eval; bot; extract)

Extended : Fm 0 → Set
Extended p = Proves (Imp graphInduction p)

include : ∀ {p} → Certified p → Extended p
include (π , ok) = impI graphInduction (extend (check-derives π ok))

total : Tree → Fm 0
total f = All (Ex (Ex (Eval (var (bound 0F)) Nil
  (CApp (CQuote (embed f)) (CQuote (var (bound 2F)))) (var (bound 1F)))))

private
  η : Env 0
  η _ = Nil

  read : ∀ {p} → Goal p → Extended p → ⟦ p ⟧ η
  read g d = extract g η λ R → Interpretation.sound R d η

  reify-return : ∀ r c v → ⟦ returns r c v ⟧ η → Certified (returns r c v)
  reify-return r c v (k , p)
    rewrite embed-sem r (η ▹ k) | embed-sem c (η ▹ k) | embed-sem v (η ▹ k) = certify p

  reify-halt : ∀ c → ⟦ halts c ⟧ η → Certified (halts c)
  reify-halt c (k , v , p) rewrite embed-sem c (η ▹ k ▹ v) = certify-halt p

  reify-call : ∀ f x → ⟦ terminatesAt f x ⟧ η → Certified (terminatesAt f x)
  reify-call f x (v , k , p)
    rewrite embed-sem f (η ▹ v ▹ k) | embed-sem x (η ▹ v ▹ k) = certify-call f x p

  at-input : ∀ f → ⟦ total f ⟧ η → ∀ x → Certified (terminatesAt f x)
  at-input f all x with all x
  ... | v , k , p rewrite embed-sem f (η ▹ x ▹ v ▹ k) = certify-call f x p

  observed : ∀ c k v → Evalᵣ k Nil c v → ⟦ halts c ⟧ η
  observed c k v p = k , v , ok
    where
      ok : Evalᵣ k Nil (⟦ embed c ⟧ᵗ (η ▹ k ▹ v)) v
      ok rewrite embed-sem c (η ▹ k ▹ v) = p

  assemble : ∀ s x → Stops (walk s) x → Certified (terminatesAt (walk s) x)
  assemble s x (v , k , run) = certify-call (walk s) x run

return-conservation : ∀ r c v → Extended (returns r c v) → Certified (returns r c v)
return-conservation r c v d = reify-return r c v (read (result (some eval)) d)

halting-conservation : ∀ c → Extended (halts c) → Certified (halts c)
halting-conservation c d = reify-halt c (read (result (some (some eval))) d)

call-conservation : ∀ f x → Extended (terminatesAt f x) → Certified (terminatesAt f x)
call-conservation f x d = reify-call f x (read (result (some (some eval))) d)

pointwise : ∀ f → Extended (total f) → ∀ x → Certified (terminatesAt f x)
pointwise f d = at-input f (read (each (result (some (some eval)))) d)

nonhalting-sound : ∀ c → Extended (Imp (halts c) Bot) → ∀ k v → ¬ Evalᵣ k Nil c v
nonhalting-sound c d k v p = read (given (some (some eval)) (result bot)) d (observed c k v p)

admissible : ∀ s x → Proves (formation s x) → Certified (terminatesAt (walk s) x)
admissible s x d = assemble s x (walk-from-proof s x (impI graphInduction d))

compile-walk : ∀ π s x → checkMarkov π ≡ just ([] ⊦ Imp graphInduction (formation s x)) →
  Certified (terminatesAt (walk s) x)
compile-walk π s x ok = assemble s x (walk-from-proof s x (replay-derives π ok))
