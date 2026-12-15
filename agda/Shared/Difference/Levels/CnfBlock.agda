{-# OPTIONS --safe #-}

-- The power ω^a for a Cantor normal form a ≥ 1 as a power block. A rank is a
-- limit part, a normal form whose exponents are at least 1 and below a, and a
-- finite part n, for λ + n, compared lexicographically. The natural sum
-- inserts the exponents of one limit part into the other and adds the finite
-- parts; insertion is strictly increasing and commutes, so the sum is
-- commutative and strictly increasing in each argument. The successor and the
-- tag act on the finite part. A term is coded by pairing the codes of its
-- leading exponent and of the rest, and decoded with the code as fuel.
module Shared.Difference.Levels.CnfBlock where

open import Shared.Ordinals.Cantor using
  (Cnf; 𝟎; ω^_+_; _<ᶜ_; zero<; head<; tail<; _≤ᶜ_; <ᶜ-trans; <ᶜ-irrefl; 𝟎≤;
   less; same; more; compare; not<; exp; Normal; ω^_+_[_]; O; ⟨_∣_⟩; wf)
  renaming (_<?_ to _<ᶜ?_; _<_ to _<ᴼ_; lt to ltᴼ)
open import Shared.Difference.Levels.Powers using (Power; pairCode; paired)
open import Shared.Difference.Levels.Presentation using (flip)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; toℕ-fromℕ<)
open import Data.Nat as ℕ using (ℕ; zero; suc; _+_; _*_; z≤n; s≤s)
open import Data.Nat.DivMod using (_mod_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using
  (+-monoˡ-<; +-monoʳ-<; <-≤-trans; +-mono-≤; *-monoˡ-≤; <-cmp; m≤n⇒m<n∨m≡n; +-identityʳ; +-suc)
open import Data.Product using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no; ¬_)

-- Proofs of order and normality are unique.
<ᶜ-irrelevant : ∀ {a b} (p q : a <ᶜ b) → p ≡ q
<ᶜ-irrelevant zero< zero< = refl
<ᶜ-irrelevant (head< p) (head< q) = cong head< (<ᶜ-irrelevant p q)
<ᶜ-irrelevant (head< p) (tail< _) = ⊥-elim (<ᶜ-irrefl p)
<ᶜ-irrelevant (tail< _) (head< q) = ⊥-elim (<ᶜ-irrefl q)
<ᶜ-irrelevant (tail< p) (tail< q) = cong tail< (<ᶜ-irrelevant p q)

≤ᶜ-irrelevant : ∀ {a b} (p q : a ≤ᶜ b) → p ≡ q
≤ᶜ-irrelevant (inj₁ p) (inj₁ q) = cong inj₁ (<ᶜ-irrelevant p q)
≤ᶜ-irrelevant (inj₁ p) (inj₂ refl) = ⊥-elim (<ᶜ-irrefl p)
≤ᶜ-irrelevant (inj₂ refl) (inj₁ q) = ⊥-elim (<ᶜ-irrefl q)
≤ᶜ-irrelevant (inj₂ refl) (inj₂ refl) = refl

normal-irrelevant : ∀ {c} (p q : Normal c) → p ≡ q
normal-irrelevant 𝟎 𝟎 = refl
normal-irrelevant (ω^ p₁ + p₂ [ p₃ ]) (ω^ q₁ + q₂ [ q₃ ])
  rewrite normal-irrelevant p₁ q₁ | normal-irrelevant p₂ q₂ | ≤ᶜ-irrelevant p₃ q₃ = refl

asym : ∀ {a b} → a <ᶜ b → ¬ b <ᶜ a
asym p q = <ᶜ-irrefl (<ᶜ-trans p q)

_≟ᶜ_ : ∀ a b → Dec (a ≡ b)
a ≟ᶜ b with compare a b
... | less p = no λ { refl → <ᶜ-irrefl p }
... | same eq = yes eq
... | more p = no λ { refl → <ᶜ-irrefl p }

_≤ᶜ?_ : ∀ a b → Dec (a ≤ᶜ b)
a ≤ᶜ? b with compare a b
... | less p = yes (inj₁ p)
... | same refl = yes (inj₂ refl)
... | more p = no λ { (inj₁ q) → asym p q ; (inj₂ refl) → <ᶜ-irrefl p }

normal? : ∀ c → Dec (Normal c)
normal? 𝟎 = yes 𝟎
normal? (ω^ a + b) with normal? a | normal? b | exp b ≤ᶜ? a
... | yes na | yes nb | yes p = yes (ω^ na + nb [ p ])
... | no ¬na | _ | _ = no λ { (ω^ na + _ [ _ ]) → ¬na na }
... | yes _ | no ¬nb | _ = no λ { (ω^ _ + nb [ _ ]) → ¬nb nb }
... | yes _ | yes _ | no ¬p = no λ { (ω^ _ + _ [ p ]) → ¬p p }

-- Insertion of an exponent, and the natural sum.
insert : Cnf → Cnf → Cnf
insert e 𝟎 = ω^ e + 𝟎
insert e (ω^ a + t) with a <ᶜ? e
... | yes _ = ω^ e + ω^ a + t
... | no _ = ω^ a + insert e t

insertYes : ∀ {e a} t → a <ᶜ e → insert e (ω^ a + t) ≡ ω^ e + ω^ a + t
insertYes {e} {a} t p with a <ᶜ? e
... | yes _ = refl
... | no n = ⊥-elim (n p)

insertNo : ∀ {e a} t → ¬ a <ᶜ e → insert e (ω^ a + t) ≡ ω^ a + insert e t
insertNo {e} {a} t n with a <ᶜ? e
... | yes p = ⊥-elim (n p)
... | no _ = refl

insert-nonzero : ∀ e t → 𝟎 <ᶜ insert e t
insert-nonzero e 𝟎 = zero<
insert-nonzero e (ω^ a + t) with a <ᶜ? e
... | yes _ = zero<
... | no _ = zero<

exp-insert : ∀ e t → exp (insert e t) ≡ e ⊎ exp (insert e t) ≡ exp t
exp-insert e 𝟎 = inj₁ refl
exp-insert e (ω^ a + t) with a <ᶜ? e
... | yes _ = inj₁ refl
... | no _ = inj₂ refl

insert-normal : ∀ {e t} → Normal e → Normal t → Normal (insert e t)
insert-normal ne 𝟎 = ω^ ne + 𝟎 [ 𝟎≤ ]
insert-normal {e} ne (ω^_+_[_] {a} {t} na nt p) with a <ᶜ? e
... | yes q = ω^ ne + (ω^ na + nt [ p ]) [ inj₁ q ]
... | no nq = ω^ na + insert-normal ne nt [ bound (exp-insert e t) ]
  where
    bound : exp (insert e t) ≡ e ⊎ exp (insert e t) ≡ exp t → exp (insert e t) ≤ᶜ a
    bound (inj₁ eq) = subst (_≤ᶜ a) (sym eq) (not< nq)
    bound (inj₂ eq) = subst (_≤ᶜ a) (sym eq) p

-- A term led by a lower exponent is below c inserted into d, if d is led by at most c.
under-insert : ∀ {a b c d} → a <ᶜ c → Normal d → exp d ≤ᶜ c → ω^ a + b <ᶜ insert c d
under-insert p 𝟎 _ = head< p
under-insert {c = c} p (ω^_+_[_] {d₁} _ _ _) le with d₁ <ᶜ? c | le
... | yes _ | _ = head< p
... | no n | inj₁ q = ⊥-elim (n q)
... | no n | inj₂ refl = head< p

insert-mono : ∀ e {t u} → Normal t → Normal u → t <ᶜ u → insert e t <ᶜ insert e u
insert-mono e _ (ω^_+_[_] {c} {d} _ _ _) zero< with c <ᶜ? e
... | yes _ = tail< zero<
... | no n with compare e c
...   | less q = head< q
...   | same refl = tail< (insert-nonzero e d)
...   | more q = ⊥-elim (n q)
insert-mono e (ω^_+_[_] {a} _ nb _) (ω^ _ + nd [ _ ]) (tail< p) with a <ᶜ? e
... | yes _ = tail< (tail< p)
... | no _ = tail< (insert-mono e nb nd p)
insert-mono e (ω^_+_[_] {a} _ _ _) (ω^_+_[_] {c} _ nd pd) (head< p) with a <ᶜ? e | c <ᶜ? e
... | yes _ | yes _ = tail< (head< p)
... | no na | yes ce = ⊥-elim (na (<ᶜ-trans p ce))
... | no _ | no _ = head< p
... | yes _ | no nc with compare e c
...   | less q = head< q
...   | same refl = tail< (under-insert p nd pd)
...   | more q = ⊥-elim (nc q)

infixl 6 _⊕ₙ_
_⊕ₙ_ : Cnf → Cnf → Cnf
𝟎 ⊕ₙ d = d
(ω^ e + c) ⊕ₙ d = insert e (c ⊕ₙ d)

⊕-normal : ∀ {c d} → Normal c → Normal d → Normal (c ⊕ₙ d)
⊕-normal 𝟎 nd = nd
⊕-normal (ω^ ne + nc [ _ ]) nd = insert-normal ne (⊕-normal nc nd)

⊕-right : ∀ {c d d′} → Normal c → Normal d → Normal d′ → d <ᶜ d′ → c ⊕ₙ d <ᶜ c ⊕ₙ d′
⊕-right 𝟎 _ _ p = p
⊕-right (ω^_+_[_] {e} _ nc _) nd nd′ p =
  insert-mono e (⊕-normal nc nd) (⊕-normal nc nd′) (⊕-right nc nd nd′ p)

-- Insertions commute.
private
  commLess : ∀ {e e′} → e <ᶜ e′ → ∀ t → insert e (insert e′ t) ≡ insert e′ (insert e t)
  commLess {e} {e′} lt 𝟎 = trans (insertNo 𝟎 (asym lt)) (sym (insertYes 𝟎 lt))
  commLess {e} {e′} lt (ω^ a + b) = cases (a <ᶜ? e) (a <ᶜ? e′)
    where
      open ≡-Reasoning
      cases : Dec (a <ᶜ e) → Dec (a <ᶜ e′) →
        insert e (insert e′ (ω^ a + b)) ≡ insert e′ (insert e (ω^ a + b))
      cases (yes ae) (yes ae′) = begin
        insert e (insert e′ (ω^ a + b)) ≡⟨ cong (insert e) (insertYes b ae′) ⟩
        insert e (ω^ e′ + ω^ a + b) ≡⟨ insertNo (ω^ a + b) (asym lt) ⟩
        ω^ e′ + insert e (ω^ a + b) ≡⟨ cong (ω^ e′ +_) (insertYes b ae) ⟩
        ω^ e′ + ω^ e + ω^ a + b ≡⟨ sym (insertYes (ω^ a + b) lt) ⟩
        insert e′ (ω^ e + ω^ a + b) ≡⟨ cong (insert e′) (sym (insertYes b ae)) ⟩
        insert e′ (insert e (ω^ a + b)) ∎
      cases (yes ae) (no nae′) = ⊥-elim (nae′ (<ᶜ-trans ae lt))
      cases (no nae) (yes ae′) = begin
        insert e (insert e′ (ω^ a + b)) ≡⟨ cong (insert e) (insertYes b ae′) ⟩
        insert e (ω^ e′ + ω^ a + b) ≡⟨ insertNo (ω^ a + b) (asym lt) ⟩
        ω^ e′ + insert e (ω^ a + b) ≡⟨ cong (ω^ e′ +_) (insertNo b nae) ⟩
        ω^ e′ + ω^ a + insert e b ≡⟨ sym (insertYes (insert e b) ae′) ⟩
        insert e′ (ω^ a + insert e b) ≡⟨ cong (insert e′) (sym (insertNo b nae)) ⟩
        insert e′ (insert e (ω^ a + b)) ∎
      cases (no nae) (no nae′) = begin
        insert e (insert e′ (ω^ a + b)) ≡⟨ cong (insert e) (insertNo b nae′) ⟩
        insert e (ω^ a + insert e′ b) ≡⟨ insertNo (insert e′ b) nae ⟩
        ω^ a + insert e (insert e′ b) ≡⟨ cong (ω^ a +_) (commLess lt b) ⟩
        ω^ a + insert e′ (insert e b) ≡⟨ sym (insertNo (insert e b) nae′) ⟩
        insert e′ (ω^ a + insert e b) ≡⟨ cong (insert e′) (sym (insertNo b nae)) ⟩
        insert e′ (insert e (ω^ a + b)) ∎

insert-comm : ∀ e e′ t → insert e (insert e′ t) ≡ insert e′ (insert e t)
insert-comm e e′ t with compare e e′
... | less p = commLess p t
... | same refl = refl
... | more p = sym (commLess p t)

insert-⊕ : ∀ e c d → insert e (c ⊕ₙ d) ≡ c ⊕ₙ insert e d
insert-⊕ e 𝟎 d = refl
insert-⊕ e (ω^ e′ + c) d = trans (insert-comm e e′ (c ⊕ₙ d)) (cong (insert e′) (insert-⊕ e c d))

-- Inserting the leading exponent or a larger one puts it in front.
insert-top : ∀ {e b} → Normal b → exp b ≤ᶜ e → insert e b ≡ ω^ e + b
insert-top 𝟎 _ = refl
insert-top (ω^_+_[_] {a} {b′} _ _ _) (inj₁ p) = insertYes b′ p
insert-top (ω^_+_[_] {a} {b′} _ nb′ p′) (inj₂ refl) =
  trans (insertNo b′ <ᶜ-irrefl) (cong (ω^ a +_) (insert-top nb′ p′))

⊕-𝟎 : ∀ {c} → Normal c → c ⊕ₙ 𝟎 ≡ c
⊕-𝟎 𝟎 = refl
⊕-𝟎 (ω^_+_[_] {e} {c′} _ nc′ p) = trans (cong (insert e) (⊕-𝟎 nc′)) (insert-top nc′ p)

⊕-comm : ∀ {c d} → Normal c → Normal d → c ⊕ₙ d ≡ d ⊕ₙ c
⊕-comm 𝟎 nd = sym (⊕-𝟎 nd)
⊕-comm {d = d} (ω^_+_[_] {e} {c′} _ nc′ p) nd = begin
  insert e (c′ ⊕ₙ d) ≡⟨ cong (insert e) (⊕-comm nc′ nd) ⟩
  insert e (d ⊕ₙ c′) ≡⟨ insert-⊕ e d c′ ⟩
  d ⊕ₙ insert e c′ ≡⟨ cong (d ⊕ₙ_) (insert-top nc′ p) ⟩
  d ⊕ₙ (ω^ e + c′) ∎
  where open ≡-Reasoning

⊕-left : ∀ {c c′ d} → Normal c → Normal c′ → Normal d → c <ᶜ c′ → c ⊕ₙ d <ᶜ c′ ⊕ₙ d
⊕-left nc nc′ nd p = subst₂ _<ᶜ_ (⊕-comm nd nc) (⊕-comm nd nc′) (⊕-right nd nc nc′ p)

-- Codes of terms, decoded with the code as fuel.
enc : Cnf → ℕ
enc 𝟎 = 0
enc (ω^ a + b) = suc (pairCode (enc a) (enc b))

dec : ℕ → ℕ → Cnf
dec zero _ = 𝟎
dec (suc f) zero = 𝟎
dec (suc f) (suc c) = ω^ dec f (proj₁ (diagonal c)) + dec f (proj₂ (diagonal c))

diagBound : ∀ s → proj₁ (diagonal s) + proj₂ (diagonal s) ℕ.≤ s
diagBound zero = z≤n
diagBound (suc s) with diagonal s | diagBound s
... | zero , j | h = s≤s (subst (ℕ._≤ s) (sym (+-identityʳ j)) h)
... | suc i , j | h = subst (ℕ._≤ suc s) (sym (+-suc i j)) (ℕₚ.m≤n⇒m≤1+n h)

dec-enc : ∀ t f → enc t ℕ.< f → dec f (enc t) ≡ t
dec-enc 𝟎 (suc f) _ = refl
dec-enc (ω^ a + b) (suc f) (s≤s lt) rewrite paired (enc a) (enc b) =
  cong₂ ω^_+_ (dec-enc a f (ℕₚ.≤-<-trans (ℕₚ.m≤m+n (enc a) (enc b)) sum<))
    (dec-enc b f (ℕₚ.≤-<-trans (ℕₚ.m≤n+m (enc b) (enc a)) sum<))
  where
    sum< : enc a + enc b ℕ.< f
    sum< = ℕₚ.≤-<-trans (subst (λ q → proj₁ q + proj₂ q ℕ.≤ pairCode (enc a) (enc b))
      (paired (enc a) (enc b)) (diagBound (pairCode (enc a) (enc b)))) lt

-- Every exponent at least 1 and below a.
data Below (a : Cnf) : Cnf → Set where
  [] : Below a 𝟎
  _∷_ : ∀ {e c} → 𝟎 <ᶜ e × e <ᶜ a → Below a c → Below a (ω^ e + c)

below-irrelevant : ∀ {a c} (p q : Below a c) → p ≡ q
below-irrelevant [] [] = refl
below-irrelevant ((p₁ , p₂) ∷ ps) ((q₁ , q₂) ∷ qs)
  rewrite <ᶜ-irrelevant p₁ q₁ | <ᶜ-irrelevant p₂ q₂ | below-irrelevant ps qs = refl

below? : ∀ a c → Dec (Below a c)
below? a 𝟎 = yes []
below? a (ω^ e + c) with 𝟎 <ᶜ? e | e <ᶜ? a | below? a c
... | yes p | yes q | yes r = yes ((p , q) ∷ r)
... | no ¬p | _ | _ = no λ { ((p , _) ∷ _) → ¬p p }
... | yes _ | no ¬q | _ = no λ { ((_ , q) ∷ _) → ¬q q }
... | yes _ | yes _ | no ¬r = no λ { (_ ∷ r) → ¬r r }

insert-below : ∀ {a e t} → 𝟎 <ᶜ e × e <ᶜ a → Below a t → Below a (insert e t)
insert-below p [] = p ∷ []
insert-below {e = e} p (_∷_ {e′} q r) with e′ <ᶜ? e
... | yes _ = p ∷ (q ∷ r)
... | no _ = q ∷ insert-below p r

⊕-below : ∀ {a c d} → Below a c → Below a d → Below a (c ⊕ₙ d)
⊕-below [] r = r
⊕-below (p ∷ q) r = insert-below p (⊕-below q r)

private
  flipMod : ∀ t → suc t mod 2 ≡ flip (t mod 2)
  flipMod zero = refl
  flipMod (suc zero) = refl
  flipMod (suc (suc t)) = flipMod t

module Block (a : Cnf) where
  -- Limit parts.
  Lim : Set
  Lim = Σ Cnf λ c → Normal c × Below a c

  lim≡ : ∀ {x y : Lim} → proj₁ x ≡ proj₁ y → x ≡ y
  lim≡ {c , p , q} {.c , p′ , q′} refl rewrite normal-irrelevant p p′ | below-irrelevant q q′ = refl

  zeroLim : Lim
  zeroLim = 𝟎 , 𝟎 , []

  _⊕ₗ_ : Lim → Lim → Lim
  (c , nc , bc) ⊕ₗ (d , nd , bd) = c ⊕ₙ d , ⊕-normal nc nd , ⊕-below bc bd

  _<ₗ_ : Lim → Lim → Set
  x <ₗ y = proj₁ x <ᶜ proj₁ y

  limAcc : ∀ x → Acc _<ₗ_ x
  limAcc x = from x (wf ⟨ proj₁ x ∣ proj₁ (proj₂ x) ⟩)
    where
      from : ∀ x → Acc _<ᴼ_ ⟨ proj₁ x ∣ proj₁ (proj₂ x) ⟩ → Acc _<ₗ_ x
      from x (acc rs) = acc λ {y} p → from y (rs (ltᴼ p))

  check : Cnf → Lim
  check c with normal? c | below? a c
  ... | yes p | yes q = c , p , q
  ... | _ | _ = zeroLim

  checked : ∀ x → check (proj₁ x) ≡ x
  checked (c , p , q) with normal? c | below? a c
  ... | yes _ | yes _ = lim≡ refl
  ... | no np | _ = ⊥-elim (np p)
  ... | yes _ | no nq = ⊥-elim (nq q)

  -- Ranks λ + n.
  B : Set
  B = Lim × ℕ

  infix 4 _⊏_
  _⊏_ : B → B → Set
  (x , n) ⊏ (y , m) = proj₁ x <ᶜ proj₁ y ⊎ (proj₁ x ≡ proj₁ y × n ℕ.< m)

  _⊏?_ : ∀ v w → Dec (v ⊏ w)
  (x , n) ⊏? (y , m) with proj₁ x <ᶜ? proj₁ y | proj₁ x ≟ᶜ proj₁ y | n ℕ.<? m
  ... | yes p | _ | _ = yes (inj₁ p)
  ... | no _ | yes eq | yes q = yes (inj₂ (eq , q))
  ... | no np | yes _ | no nq = no λ { (inj₁ p) → np p ; (inj₂ (_ , q)) → nq q }
  ... | no np | no ne | _ = no λ { (inj₁ p) → np p ; (inj₂ (eq , _)) → ne eq }

  irreflexive : ∀ {v} → v ⊏ v → ⊥
  irreflexive (inj₁ p) = <ᶜ-irrefl p
  irreflexive (inj₂ (_ , q)) = ℕₚ.<-irrefl refl q

  transitive : ∀ {u v w} → u ⊏ v → v ⊏ w → u ⊏ w
  transitive (inj₁ p) (inj₁ q) = inj₁ (<ᶜ-trans p q)
  transitive {u} (inj₁ p) (inj₂ (eq , _)) = inj₁ (subst (proj₁ (proj₁ u) <ᶜ_) eq p)
  transitive {w = w} (inj₂ (eq , _)) (inj₁ q) = inj₁ (subst (_<ᶜ proj₁ (proj₁ w)) (sym eq) q)
  transitive (inj₂ (eq , p)) (inj₂ (eq′ , q)) = inj₂ (trans eq eq′ , ℕₚ.<-trans p q)

  trichotomous : ∀ v w → v ⊏ w ⊎ v ≡ w ⊎ w ⊏ v
  trichotomous (x , n) (y , m) with compare (proj₁ x) (proj₁ y)
  ... | less p = inj₁ (inj₁ p)
  ... | more p = inj₂ (inj₂ (inj₁ p))
  ... | same eq with <-cmp n m
  ...   | tri< q _ _ = inj₁ (inj₂ (eq , q))
  ...   | tri≈ _ refl _ = inj₂ (inj₁ (cong₂ _,_ (lim≡ eq) refl))
  ...   | tri> _ _ q = inj₂ (inj₂ (inj₂ (sym eq , q)))

  accessible : ∀ v → Acc _⊏_ v
  accessible (x , n) = outer x (limAcc x) n (<-wellFounded n)
    where
      outer : ∀ x → Acc _<ₗ_ x → ∀ n → Acc ℕ._<_ n → Acc _⊏_ (x , n)
      outer x (acc rx) = inner
        where
          inner : ∀ n → Acc ℕ._<_ n → Acc _⊏_ (x , n)
          inner n (acc rn) = acc λ
            { {y , m} (inj₁ p) → outer y (rx p) m (<-wellFounded m)
            ; {y , m} (inj₂ (eq , q)) → subst (λ z → Acc _⊏_ (z , m)) (sym (lim≡ eq)) (inner m (rn q)) }

  nought : B
  nought = zeroLim , 0

  least : ∀ v → v ⊏ nought → ⊥
  least _ (inj₁ ())
  least _ (inj₂ (_ , ()))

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

  decode : ℕ → B
  decode c = check (dec (suc (proj₁ (diagonal c))) (proj₁ (diagonal c))) , proj₂ (diagonal c)

  encode : B → ℕ
  encode (x , n) = pairCode (enc (proj₁ x)) n

  decoded : ∀ v → decode (encode v) ≡ v
  decoded (x , n) rewrite paired (enc (proj₁ x)) n =
    cong₂ _,_ (trans (cong check (dec-enc (proj₁ x) _ ℕₚ.≤-refl)) (checked x)) refl

  block : Power
  block = record
    { B = B
    ; _⊏_ = _⊏_
    ; _⊏?_ = _⊏?_
    ; irreflexive = λ {v} → irreflexive {v}
    ; transitive = λ {u} {v} {w} → transitive {u} {v} {w}
    ; trichotomous = trichotomous
    ; accessible = accessible
    ; nought = nought
    ; least = least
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
    ; decode = decode
    ; encode = encode
    ; decoded = decoded
    }
