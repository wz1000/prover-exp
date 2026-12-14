{-# OPTIONS --safe #-}

-- The lists of exponentiation.px over an order, read as ordinals.
--
-- Over an order (m, l), listsOf(m, l) (isDescending m l) accepts the lists
-- of members, none greater than the one before it, and lexOf(l)
-- (lexBelow l) compares them as words; a list stands for the sum of ω to
-- the power of each of its members. Given a reading of the order
-- (DenoteVeblen), this reading of the lists is again one (`powers`), and
-- if the members are read as exactly the ordinals below c, the lists are
-- read as exactly those below ω^c (`powers-exactly`). ω^c is the single
-- term φ(a, b) for (a, b) = power c: φ(0, c), unless c is itself an
-- ε-number φ(a, b) with 0 < a.
module Shared.Denotation.DenotePowers where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Denotation.DenoteVeblen as DenoteVeblen using (Reading; Exactly)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil)
open import Shared.Ordinals.Veblen as Veblen
  using ( T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; zero<; head<; tail<; ⟨_,_⟩≺⟨_,_⟩; _≤ᵛ_; _<ᵛ?_
        ; heads; ≺-trans; ≺-irrefl; <ᵛ-trans; 𝟎≤; lead; Unfixed; low; Normal; φ⟨_,_⟩+_[_,_])
import Shared.Ordinals.Veblen as V
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (φᵛ; φᵛ-normal; φᵛ-mono₂)

-- ω^c as a single term.

power : T → T × T
power 𝟎 = 𝟎 , 𝟎
power φ⟨ a₁ , b₁ ⟩ with 𝟎 <ᵛ? a₁
... | yes _ = a₁ , b₁
... | no _ = 𝟎 , φ⟨ a₁ , b₁ ⟩
power b@(φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = 𝟎 , b

base exponent : T → T
base c = proj₁ (power c)
exponent c = proj₂ (power c)

power-is : ∀ c → φ⟨ base c , exponent c ⟩ ≡ φᵛ 𝟎 c
power-is 𝟎 = refl
power-is φ⟨ a₁ , b₁ ⟩ with 𝟎 <ᵛ? a₁
... | yes _ = refl
... | no _ = refl
power-is (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = refl

private
  variable
    a b c c′ x y : T

power-mono : c <ᵛ c′ → ⟨ base c , exponent c ⟩≺⟨ base c′ , exponent c′ ⟩
power-mono {c} {c′} p = heads (subst₂ _<ᵛ_ (sym (power-is c)) (sym (power-is c′)) (φᵛ-mono₂ p))

power-normal : Normal c → Normal (base c) × Normal (exponent c) × Unfixed (base c) (exponent c)
power-normal {c} n with subst Normal (sym (power-is c)) (φᵛ-normal V.𝟎 n)
... | φ⟨ na , nb ⟩+ _ [ u , _ ] = na , nb , u

power-reflect : Normal c → Normal c′ → ⟨ base c , exponent c ⟩≺⟨ base c′ , exponent c′ ⟩ → c <ᵛ c′
power-reflect {c} {c′} n n′ p with V.compare n n′
... | V.less q = q
... | V.same refl = ⊥-elim (≺-irrefl _ _ p)
... | V.more q = ⊥-elim (≺-irrefl _ _ (≺-trans p (power-mono q)))

power-injective : Normal c → Normal c′ → base c ≡ base c′ → exponent c ≡ exponent c′ → c ≡ c′
power-injective {c} {c′} n n′ e₁ e₂ with V.compare n n′
... | V.same e = e
... | V.less q = ⊥-elim (≺-irrefl _ _ (subst₂ (λ u v → ⟨ base c , exponent c ⟩≺⟨ u , v ⟩)
                                         (sym e₁) (sym e₂) (power-mono q)))
... | V.more q = ⊥-elim (≺-irrefl _ _ (subst₂ (λ u v → ⟨ base c′ , exponent c′ ⟩≺⟨ u , v ⟩)
                                         e₁ e₂ (power-mono q)))

below-zero : a ≤ᵛ 𝟎 → a ≡ 𝟎
below-zero (inj₂ e) = e

-- Every single term in normal form is ω^e for some e in normal form.
logarithm : Normal a → Normal b → Unfixed a b → Σ T λ e → Normal e × base e ≡ a × exponent e ≡ b
logarithm {𝟎} _ V.𝟎 _ = 𝟎 , V.𝟎 , refl , refl
logarithm {𝟎} _ nb@(φ⟨ _ , _ ⟩+ V.𝟎 [ _ , _ ]) (low q) with below-zero q
... | refl = _ , nb , refl , refl
logarithm {𝟎} _ nb@(φ⟨ _ , _ ⟩+ (φ⟨ _ , _ ⟩+ _ [ _ , _ ]) [ _ , _ ]) _ = _ , nb , refl , refl
logarithm {φ⟨ _ , _ ⟩+ _} na nb u = _ , φ⟨ na , nb ⟩+ V.𝟎 [ u , 𝟎≤ ] , refl , refl

heads≡ : ∀ {a b a′ b′ c d} → a ≡ a′ → b ≡ b′ → c <ᵛ d → φ⟨ a , b ⟩+ c <ᵛ φ⟨ a′ , b′ ⟩+ d
heads≡ refl refl p = tail< p

split< : ∀ {a b c a′ b′ d} → φ⟨ a , b ⟩+ c <ᵛ φ⟨ a′ , b′ ⟩+ d →
         ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ ⊎ ((a ≡ a′) × (b ≡ b′) × c <ᵛ d)
split< (head< p) = inj₁ p
split< (tail< p) = inj₂ (refl , refl , p)

φ-injective : ∀ {a b c a′ b′ c′} → φ⟨ a , b ⟩+ c ≡ φ⟨ a′ , b′ ⟩+ c′ → (a ≡ a′) × (b ≡ b′) × (c ≡ c′)
φ-injective refl = refl , refl , refl

equal : ∀ {s t} → s ≡ t → (s == t) ≡ true
equal {s} refl = self s

rest-below : ∀ {a b a′ b′} c → lead c ≤ᵛ φ⟨ a , b ⟩ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → c <ᵛ φ⟨ a′ , b′ ⟩
rest-below 𝟎 _ _ = zero<
rest-below (φ⟨ _ , _ ⟩+ _) (inj₁ p) q = head< (≺-trans (heads p) q)
rest-below (φ⟨ _ , _ ⟩+ _) (inj₂ refl) q = head< q

-- The reading of the lists.

module Lists {m l} (r : Reading m l) where
  open Reading r renaming
    (read to ι; normal to ι-normal; injective to ι-injective; keeps to ι-keeps; reflects to ι-reflects)

  -- A list is read as the sum of ω to the power of each of its members.
  ⟦_⟧ : Tree → T
  ⟦ atom _ ⟧ = 𝟎
  ⟦ x ∙ xs ⟧ = φ⟨ base (ι x) , exponent (ι x) ⟩+ ⟦ xs ⟧

  record Listed (t : Tree) : Set where
    constructor listed
    field accepted : isDescending m l t ≡ true

  entries : ∀ {x xs} → Listed (x ∙ xs) → (m x ≡ true) × (boundedBy l x xs ≡ true) × Listed xs
  entries {x} {xs} (listed e) with both-true (m x) e
  ... | mx , e′ with both-true (boundedBy l x xs) e′
  ...   | bx , dxs = mx , bx , listed dxs

  private
    keeps′ : ∀ {x y} → m x ≡ true → m y ≡ true → l x y ≡ true →
             ⟨ base (ι x) , exponent (ι x) ⟩≺⟨ base (ι y) , exponent (ι y) ⟩
    keeps′ mx my e = power-mono (ι-keeps mx my e)

    reflects′ : ∀ {x y} → m x ≡ true → m y ≡ true →
                ⟨ base (ι x) , exponent (ι x) ⟩≺⟨ base (ι y) , exponent (ι y) ⟩ → l x y ≡ true
    reflects′ mx my p = ι-reflects mx my (power-reflect (ι-normal mx) (ι-normal my) p)

    same′ : ∀ {x y} → m x ≡ true → m y ≡ true →
            base (ι x) ≡ base (ι y) → exponent (ι x) ≡ exponent (ι y) → x ≡ y
    same′ mx my e₁ e₂ = ι-injective mx my (power-injective (ι-normal mx) (ι-normal my) e₁ e₂)

  sound : ∀ {s t} → Listed s → Listed t → lexBelow l s t ≡ true → ⟦ s ⟧ <ᵛ ⟦ t ⟧
  sound {s} {atom _} _ _ ()
  sound {atom _} {y ∙ t} _ _ _ = zero<
  sound {x ∙ s} {y ∙ t} ds dt e with entries ds | entries dt | decide (l x y)
  ... | mx , _ , _ | my , _ , _ | inj₁ p = head< (keeps′ mx my p)
  ... | _ , _ , ds′ | _ , _ , dt′ | inj₂ p with decide (x == y)
  ...   | inj₁ q =
    heads≡ (cong (λ z → base (ι z)) (same q)) (cong (λ z → exponent (ι z)) (same q))
           (sound ds′ dt′ (if-true q (if-false p e)))
  ...   | inj₂ q with () ← if-false q (if-false p e)

  complete : ∀ {s t} → Listed s → Listed t → ⟦ s ⟧ <ᵛ ⟦ t ⟧ → lexBelow l s t ≡ true
  complete {s} {atom _} _ _ ()
  complete {atom _} {y ∙ t} _ _ _ = refl
  complete {x ∙ s} {y ∙ t} ds dt p with entries ds | entries dt | split< p
  ... | mx , _ , _ | my , _ , _ | inj₁ q = by-then (reflects′ mx my q) refl
  ... | mx , _ , ds′ | my , _ , dt′ | inj₂ (e₁ , e₂ , q) with decide (l x y)
  ...   | inj₁ lxy = by-then lxy refl
  ...   | inj₂ nlxy = by-else nlxy (by-then (equal (same′ mx my e₁ e₂)) (complete ds′ dt′ q))

  normal : ∀ {t} → Listed t → Normal ⟦ t ⟧
  normal {atom _} _ = V.𝟎
  normal {x ∙ xs} d with entries d
  ... | mx , bx , dxs with power-normal (ι-normal mx)
  ...   | na , nb , u = φ⟨ na , nb ⟩+ normal dxs [ u , bound xs dxs bx ]
    where
      bound : ∀ xs → Listed xs → boundedBy l x xs ≡ true →
              lead ⟦ xs ⟧ ≤ᵛ φ⟨ base (ι x) , exponent (ι x) ⟩
      bound (atom _) _ _ = 𝟎≤
      bound (y ∙ ys) dy b with entries dy | decide (y == x)
      ... | _ | inj₁ q = inj₂ (cong (λ z → φ⟨ base (ι z) , exponent (ι z) ⟩) (same q))
      ... | my , _ | inj₂ q = inj₁ (head< (keeps′ my mx (if-false q b)))

  injective : ∀ {s t} → Listed s → Listed t → ⟦ s ⟧ ≡ ⟦ t ⟧ → s ≡ t
  injective {atom s} {atom t} (listed ds) (listed dt) _ =
    trans (same {atom s} {Nil} ds) (sym (same {atom t} {Nil} dt))
  injective {atom _} {_ ∙ _} _ _ ()
  injective {_ ∙ _} {atom _} _ _ ()
  injective {x ∙ s} {y ∙ t} ds dt e with entries ds | entries dt | φ-injective e
  ... | mx , _ , ds′ | my , _ , dt′ | e₁ , e₂ , e₃ = cong₂ _∙_ (same′ mx my e₁ e₂) (injective ds′ dt′ e₃)

  -- Below ω^c.

  below : ∀ {c} → (∀ {a} → m a ≡ true → ι a <ᵛ c) → ∀ {t} → Listed t → ⟦ t ⟧ <ᵛ φ⟨ base c , exponent c ⟩
  below h {atom _} _ = zero<
  below h {x ∙ t} d with entries d
  ... | mx , _ = head< (power-mono (h mx))

  bound-complete : ∀ {x t} → m x ≡ true → Listed t →
                   lead ⟦ t ⟧ ≤ᵛ φ⟨ base (ι x) , exponent (ι x) ⟩ → boundedBy l x t ≡ true
  bound-complete {t = atom _} _ _ _ = refl
  bound-complete {x} {y ∙ t} mx dt le with entries dt | le
  ... | my , _ | inj₂ e with φ-injective e
  ...   | e₁ , e₂ , _ = by-then (equal (same′ my mx e₁ e₂)) refl
  bound-complete {x} {y ∙ t} mx dt le | my , _ | inj₁ q with decide (y == x)
  ...   | inj₁ q′ = by-then q′ refl
  ...   | inj₂ q′ = by-else q′ (reflects′ my mx (heads q))

  onto : ∀ {c} → Normal c → (∀ {y} → Normal y → y <ᵛ c → Σ Tree λ a → m a ≡ true × ι a ≡ y) →
         ∀ {y} → Normal y → y <ᵛ φ⟨ base c , exponent c ⟩ → Σ Tree λ t → Listed t × ⟦ t ⟧ ≡ y
  onto nc h V.𝟎 _ = Nil , listed (self Nil) , refl
  onto nc h (φ⟨ na , nb ⟩+ nr [ u , le ]) p with logarithm na nb u
  ... | e , ne , refl , refl with h ne (power-reflect ne nc (heads p))
  ...   | x , mx , refl with onto nc h nr (rest-below _ le (heads p))
  ...     | t , dt , refl =
    x ∙ t , listed (both-intro mx (both-intro (bound-complete mx dt le) (Listed.accepted dt))) , refl

-- The theorems.

module _ {m l} where

  -- The lists over a read order are read.
  powers : Reading m l → Reading (isDescending m l) (lexBelow l)
  powers r = record
    { read = ⟦_⟧
    ; normal = λ {t} e → normal (listed {t} e)
    ; injective = λ {s} {t} ds dt → injective (listed {s} ds) (listed {t} dt)
    ; keeps = λ {s} {t} ds dt → sound (listed {s} ds) (listed {t} dt)
    ; reflects = λ {s} {t} ds dt → complete (listed {s} ds) (listed {t} dt)
    }
    where open Lists r

  -- If the members are read as the ordinals below c, the lists are read
  -- as those below ω^c.
  powers-exactly : ∀ {r : Reading m l} {c} → Normal c → Exactly r c → Exactly (powers r) (φᵛ 𝟎 c)
  powers-exactly {r} {c} nc e = record
    { bounded = λ {t} d → subst (Lists.⟦_⟧ r t <ᵛ_) (power-is c) (below bounded (listed {t} d))
    ; onto = λ n p → reached (onto nc onto′ n (subst (_ <ᵛ_) (sym (power-is c)) p))
    }
    where
      open Lists r
      open Exactly e renaming (onto to onto′)
      reached : ∀ {y} → Σ Tree (λ t → Listed t × ⟦ t ⟧ ≡ y) →
                Σ Tree λ t → isDescending m l t ≡ true × ⟦ t ⟧ ≡ y
      reached (t , listed d , q) = t , d , q
