{-# OPTIONS --safe #-}

module Shared.Evaluation.Certificate where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Product using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Shared.Evaluation.Completeness using (eval-complete)
open import Shared.Evaluation.Evaluation using (Evalᵣ)
open import Shared.Evaluation.Evaluator using (eval)
open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Step using (check; _⊦_; proof; ExI; EvalRun)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Model using (sub-embed)

Certified : Fm 0 → Set
Certified p = ∃ λ π → check π ≡ just ([] ⊦ p)

private
  variable
    k env code v : Tree

  introduce : ∀ q t {p} → instantiate t q ≡ p → Certified p → Certified (Ex q)
  introduce q t refl (π , ok) = proof (ExI q t π) , accepted
    where
      accepted : check (proof (ExI q t π)) ≡ just ([] ⊦ Ex q)
      accepted rewrite ok with instantiate t q ≟ᶠ instantiate t q
      ... | yes _ = refl
      ... | no ne = ⊥-elim (ne refl)

  run : ∀ budget env code {v d} → eval budget env code ≡ just (v , d) →
    Certified (Eval (embed (numeral d)) (embed env) (embed code) (embed v))
  run budget env code {v} {d} ok = proof (EvalRun budget env code) , accepted
    where
      accepted : check (proof (EvalRun budget env code)) ≡
        just ([] ⊦ Eval (embed (numeral d)) (embed env) (embed code) (embed v))
      accepted rewrite ok = refl

  at-value : Tree → Tree → Tree → Fm 1
  at-value r c w = Eval (var (bound 0F)) (embed r) (embed c) (embed w)

  at-depth : Tree → Tree → Fm 1
  at-depth c n = Eval (embed n) Nil (embed c) (var (bound 0F))

  some-value : Tree → Fm 1
  some-value c = Ex (Eval (var (bound 1F)) Nil (embed c) (var (bound 0F)))

  some-depth : Tree → Fm 1
  some-depth c = Ex (Eval (var (bound 0F)) Nil (embed c) (var (bound 1F)))

returns : Tree → Tree → Tree → Fm 0
returns r c w = Ex (at-value r c w)

halts : Tree → Fm 0
halts c = Ex (some-value c)

terminatesAt : Tree → Tree → Fm 0
terminatesAt f x = Ex (some-depth (CApp (CQuote f) (CQuote x)))

certify : Evalᵣ k env code v → Certified (returns env code v)
certify {env = r} {code = c} {v = w} p with eval-complete p
... | budget , d , ok = introduce (at-value r c w) t same (run budget r c ok)
  where
    t = embed {0} (numeral d)
    same : instantiate t (at-value r c w) ≡ Eval t (embed r) (embed c) (embed w)
    same rewrite sub-embed (at t) r | sub-embed (at t) c | sub-embed (at t) w = refl

certify-halt : Evalᵣ k Nil code v → Certified (halts code)
certify-halt {code = c} {v = w} p with eval-complete p
... | budget , d , ok = introduce (some-value c) (embed n) outer
  (introduce (at-depth c n) (embed w) inner (run budget Nil c ok))
  where
    n = numeral d
    outer : instantiate (embed n) (some-value c) ≡ Ex (at-depth c n)
    outer rewrite sub-embed {0} {1} (λ x → var (up x)) n | sub-embed {2} {1} (under (at (embed n))) c = refl
    inner : instantiate (embed w) (at-depth c n) ≡ Eval (embed n) Nil (embed c) (embed w)
    inner rewrite sub-embed {1} {0} (at (embed w)) n | sub-embed {1} {0} (at (embed w)) c = refl

certify-call : ∀ f x → Evalᵣ k Nil (CApp (CQuote f) (CQuote x)) v → Certified (terminatesAt f x)
certify-call {v = w} f x p = introduce (some-depth c) (embed w) same (certify p)
  where
    c = CApp (CQuote f) (CQuote x)
    same : instantiate (embed w) (some-depth c) ≡ returns Nil c w
    same rewrite sub-embed {2} {1} (under (at (embed w))) c | sub-embed {0} {1} (λ x → var (up x)) w = refl
