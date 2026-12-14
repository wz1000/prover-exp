{-# OPTIONS --safe #-}

module Shared.Difference.Translation where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Copy using (module Trace)
open import Shared.Difference.Finite
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; suc; _≤_; _⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

module Slice {c n : ℕ} (L : Codes.Code c n) (default : Fin (suc c)) where
  open Codes c n
  module L = Code L
  module T = Code (single L default)
  Strategy = ⟦ T.shape ⟧

  module Run {X : Set}
    (out : Index → ℕ → X → Set) (E : X → Set)
    (grows : ∀ i {s t x} → s ≤ t → out i s x → out i t x)
    (rank : Strategy → ℕ → T.Rank)
    (start : ∀ s → rank s 0 ≡ inj₂ tt)
    (step : ∀ s k → rank s (suc k) ≡ rank s k ⊎ T._≺_ (rank s (suc k)) (rank s k))
    (d : Index) (answer : Colour) where

    module At (s : Strategy) =
      Trace T._≺_ T.label answer (rank s) (T.source s) out E grows (step s)

    Names : Index → Set
    Names i = (∀ {k x} → out i k x → E x) × (∀ {x} → E x → ∃ λ k → out i k x)

    Seen : T.Records
    Seen s r = ∃ λ k → At.Record s k × rank s k ≡ r

    Hit : L.Rank → Set
    Hit r = T.Test Seen (inj₁ r)

    -- Correctness is only required when the procedure names this point.
    module Proof (actual : Names d) (correct : ∀ s → At.Correct s) where
      force : T.Forced Seen d answer
      force s _ (k , recordAt , refl) picks least =
        At.forced s (correct s) k (before k recordAt) (subst Names (sym picks) actual)
          (λ j seen → least (rank s j) (j , seen , refl))
        where
          before : ∀ j → At.Record s j → At.Compatible s j
          before 0 compatible = compatible
          before (suc _) (compatible , _) = compatible

      least-hit : ∀ r → Hit r → (∀ q → Hit q → L._≺_ q r → ⊥) → L.label r ≡ answer
      least-hit r hit minimal = T.correct Seen d answer force (inj₁ r) hit least
        where
          least : ∀ q → T.Test Seen q → T._≺_ q (inj₁ r) → ⊥
          least (inj₁ q) = minimal q
          least (inj₂ _) _ ()

      no-hit : (∀ q → Hit q → ⊥) → default ≡ answer
      no-hit none = T.correct Seen d answer force (inj₂ tt) initial least
        where
          initial : T.Test Seen (inj₂ tt)
          initial = (λ _ → inj₂ tt) , (λ s → 0 , (λ ()) , start s) , refl

          least : ∀ q → T.Test Seen q → T._≺_ q (inj₂ tt) → ⊥
          least (inj₁ q) hit _ = none q hit
          least (inj₂ _) _ ()

    module Indices {I : Set} (index : Strategy → I) (W : I → X → Set)
      (test : I → L.Rank → Set)
      (emitted : ∀ s k x → At.emit s k x → W (index s) x)
      (exhaustive : ∀ s x → W (index s) x → ∃ λ k → At.emit s k x)
      (genuine : ∀ s k r → rank s k ≡ inj₁ r → test (index s) r)
      (fair : ∀ s q → test (index s) q → ∃ λ j → ∀ k → j ≤ k →
        T._≺_ (inj₁ q) (rank s k) → ⊥) where

      Valid : I → Set
      Valid e = (∀ x → W e x → E x) × (∀ x → E x → W e x)

      module Classifier
        (least : ∀ e → Valid e → ∀ r → test e r →
          (∀ q → test e q → L._≺_ q r → ⊥) → L.label r ≡ answer)
        (missing : ∀ e → Valid e → (∀ q → test e q → ⊥) → default ≡ answer) where

        correct : ∀ s → At.Correct s
        correct s (safe , all) k stable = decide (rank s k) refl
          where
            valid : Valid (index s)
            valid = only , covers
              where
                only : ∀ x → W (index s) x → E x
                only x w with exhaustive s x w
                ... | j , seen = safe seen

                covers : ∀ x → E x → W (index s) x
                covers x p with all p
                ... | j , seen = emitted s j x seen

            bound : ∀ q → test (index s) q → T._≺_ (inj₁ q) (rank s k) → ⊥
            bound q hit lt with fair s q hit
            ... | j , after = after (k ⊔ j) (m≤n⊔m k j)
              (subst (T._≺_ (inj₁ q)) (sym (stable _ (m≤m⊔n k j))) lt)

            decide : ∀ r → rank s k ≡ r → T.label r ≡ answer
            decide (inj₁ r) eq = least _ valid r (genuine s k r eq) λ q hit lt →
              bound q hit (subst (T._≺_ (inj₁ q)) (sym eq) lt)
            decide (inj₂ _) eq = missing _ valid λ q hit →
              bound q hit (subst (T._≺_ (inj₁ q)) (sym eq) tt)

        module Result (actual : Names d) = Proof actual correct
