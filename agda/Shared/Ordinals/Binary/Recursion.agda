{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Recursion where

open import Shared.Ordinals.Binary.Forest
open import Shared.Ordinals.Binary.Matrix
open import Shared.Ordinals.Binary.Diagonal using (E₂)
open import Shared.Ordinals.Binary.Support using (Classical)
open import Shared.Kernel.Syntax using (Tree; _∙_; numeral; Nil)
open import Shared.Semantics.Types using (_·_⇓_; ⇓-deterministic)
open import Shared.Evaluation.Certificate using (Certified; terminatesAt; certify-call)
open import Data.List.Base using (map)

column : Cell → Tree
column blank = Nil
column (one-row d) = numeral d ∙ Nil
column (two-rows d c) = numeral d ∙ numeral c ∙ Nil
column (three-rows d c a) = numeral d ∙ numeral c ∙ numeral a ∙ Nil

encode : Matrix → Tree
encode [] = Nil
encode (x ∷ xs) = column x ∙ encode xs

private
  variable
    xs ys : Matrix
    c f x y : Tree

Rectangular : Matrix → Set
Rectangular xs = ∃₂ λ h p → xs ≡ map (keep h) p

trimmed : ∀ p → Rectangular (trim p)
trimmed p = rows p , p , refl

full : Rectangular diagonal
full = 3 , E₂ , refl

induct : (P : Tree → Set) →
  (∀ zs → (∀ {ws} → Branch ws zs → P (encode ws)) → P (encode zs)) →
  Acc Branch xs → P (encode xs)
induct P step₁ (acc rec) = step₁ _ (λ m → induct P step₁ (rec m))

Returns : Tree → Tree → Set
Returns f x = ∃ λ y → f · x ⇓ y

certified : Returns f x → Certified (terminatesAt f x)
certified {f} {x} (_ , _ , run) = certify-call f x run

recursive-call : Classical → ∀ f →
  (∀ zs → (∀ {ws} → Branch ws zs → Returns f (encode ws)) → Returns f (encode zs)) →
  Certified (terminatesAt f (encode diagonal))
recursive-call em f step₁ = certified (induct (Returns f) step₁ (accessible em))

data Child (c : Tree) (y x : Tree) : Set where
  via : ∀ n → c · (x ∙ numeral n) ⇓ (y ∙ Nil) → Child c y x

Refines : Tree → Set
Refines c = ∀ {xs y} → Rectangular xs → Child c y (encode xs) →
            ∃ λ ys → Branch ys xs × y ≡ encode ys

transfer-cuts : Refines c → Rectangular xs → Acc Branch xs → Acc (Child c) (encode xs)
transfer-cuts {c} {xs} ref rect (acc rec) = acc go
  where
  go : ∀ {y} → Child c y (encode xs) → Acc (Child c) y
  go p with ref rect p
  ... | _ , m@(step n) , refl = transfer-cuts ref (trimmed _) (rec m)

Follows : Tree → Tree → Set
Follows c f = ∀ z → (∀ {w} → Child c w z → Returns f w) → Returns f z

follows-cuts : Follows c f → Acc (Child c) x → Returns f x
follows-cuts step₁ (acc rec) = step₁ _ (λ m → follows-cuts step₁ (rec m))

certify-descent : Classical → Refines c → Follows c f → Certified (terminatesAt f (encode diagonal))
certify-descent em ref follows =
  certified (follows-cuts follows (transfer-cuts ref full (accessible em)))

Computes : Tree → Set
Computes c =
  (∀ n → c · (Nil ∙ numeral n) ⇓ Nil) ×
  (∀ n w zs → Rectangular (w ∷ zs) →
    c · (encode (w ∷ zs) ∙ numeral n) ⇓ (encode (matrixStep n w zs) ∙ Nil))

no-extra-children : Computes c → Refines c
no-extra-children (end , more) {[]} rect (via n run) with ⇓-deterministic run (end n)
... | ()
no-extra-children (end , more) {w ∷ zs} rect (via n run) with ⇓-deterministic run (more n w zs rect)
... | refl = _ , step n , refl

Progress : Tree → (Tree → Set) → Set
Progress c P = ∀ z → (∀ n → (c · (z ∙ numeral n) ⇓ Nil) ⊎
  (∃ λ w → (c · (z ∙ numeral n) ⇓ (w ∙ Nil)) × P w)) → P z

progressive : ∀ {P} → Computes c → Progress c P → Rectangular xs → Acc Branch xs → P (encode xs)
progressive {xs = []} (end , more) prog rect acc₁ = prog Nil λ n → inj₁ (end n)
progressive {xs = w ∷ zs} run@(_ , more) prog rect (acc rec) =
  prog (encode (w ∷ zs)) λ n → inj₂ (_ , more n w zs rect ,
    progressive run prog (trimmed _) (rec (step n)))

at-diagonal : Classical → ∀ {P} → Computes c → Progress c P → P (encode diagonal)
at-diagonal em run prog = progressive run prog full (accessible em)
