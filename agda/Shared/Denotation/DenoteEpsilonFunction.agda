{-# OPTIONS --safe #-}

-- The notations of theories/Shared/Ordinals/veblen.px over an order, read as ordinals.
--
-- Over an order (m, l), an exponent is a member b of the order, tagged
-- Eps, which stands for ε_b, or a notation, and a notation is a list of
-- exponents, none greater than the one before it, standing for the sum of
-- ω to the power of each of its exponents. With the members read as
-- ordinals below c, what epsBelow says is so of what the exponents stand
-- for, and veblenOrder of what the notations stand for: every notation
-- veblenMember accepts is read as an ordinal below ε_c in normal form,
-- and a notation below another as a lesser one (`sound`, `bounded`). So
-- the order of all the notations is well-founded (`wellFounded`), and
-- its notations stand for ordinals below ε_c.
--
-- It is not a linear order: ε₀ is written both as [Eps 0] and as
-- [[Eps 0]], two notations neither of which is below the other
-- (`not-linear`). The file says so, and proves the order linear on
-- notations in normal form only (epsNormalIn).
module Shared.Denotation.DenoteEpsilonFunction where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)

open import Shared.Denotation.DenoteCantor as DenoteCantor using (isOrdinal; precedes)
open import Shared.Denotation.DenoteEpsilon as DenoteEpsilon using (memberOf; one-normal)
open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Denotation.DenotePowers as DenotePowers using (base; exponent; power-is; power-mono; power-normal; heads≡)
open import Shared.Denotation.DenoteTowers as DenoteTowers using (Member; member; written; accepted; epsilon)
open import Shared.Denotation.DenoteVeblen as DenoteVeblen using (Reading; Exactly)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil)
open import Shared.Ordinals.Veblen as Veblen
  using ( T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; zero<; head<; tail<; _≤ᵛ_; 𝟎≤; lead; Normal; φ⟨_,_⟩+_[_,_]
        ; O; ⟨_∣_⟩; lt; wf)
import Shared.Ordinals.Veblen as V
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (φᵛ; φᵛ-normal; φᵛ-mono₂; φᵛ-fixed)

-- theories/Shared/Ordinals/veblen.px

-- def isEps = fun x -> case x of { Eps :: u -> True ; _ -> False }
isEps : Tree → Bool
isEps (atom _) = false
isEps (t ∙ u) = if t == atom "Eps" then true else false

-- def isAPair = fun x -> case x of { a :: b -> True ; _ -> False }
isAPair : Tree → Bool
isAPair (atom _) = false
isAPair (_ ∙ _) = true

-- case t of { a :: b -> f a b ; _ -> d }
case′ : {A : Set} → Tree → (Tree → Tree → A) → A → A
case′ (a ∙ b) f d = f a b
case′ (atom _) f d = d

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} →
          a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

module Programs (m : Tree → Bool) (l : Tree → Tree → Bool) where

  -- def rec epsBelow = fun l x y ->
  --   if isEps x
  --     then
  --       (if isEps y
  --         then l (memberOf x) (memberOf y)
  --         else
  --           (case y of
  --             { e :: rest -> (if epsBelow l x e then True else (if x == e then isAPair rest else False))
  --             ; _ -> False
  --             }))
  --     else
  --       (if isEps y
  --         then (case x of { e :: rest -> epsBelow l e y ; _ -> True })
  --         else lexBelow (Clo [epsBelow, l] (App (App (Var 1) (Var 2)) (Var 0))) x y)
  --
  -- The two inner cases are epsBelowFirst and firstBelowEps, and
  -- lexBelow (epsBelow l) is lexEps; epsBelow-is states the program as
  -- written.
  mutual
    epsBelow : Tree → Tree → Bool
    epsBelow x y =
      if isEps x
        then (if isEps y then l (memberOf x) (memberOf y) else epsBelowFirst x y)
        else (if isEps y then firstBelowEps x y else lexEps x y)

    epsBelowFirst : Tree → Tree → Bool
    epsBelowFirst x (atom _) = false
    epsBelowFirst x (e ∙ rest) = if epsBelow x e then true else (if x == e then isAPair rest else false)

    firstBelowEps : Tree → Tree → Bool
    firstBelowEps (atom _) y = true
    firstBelowEps (e ∙ rest) y = epsBelow e y

    lexEps : Tree → Tree → Bool
    lexEps a (atom _) = false
    lexEps (atom _) (y ∙ ys) = true
    lexEps (x ∙ xs) (y ∙ ys) = if epsBelow x y then true else (if x == y then lexEps xs ys else false)

  -- def rec epsIn = fun m l x ->
  --   if isEps x
  --     then m (memberOf x)
  --     else
  --       isDescending
  --         (Clo [epsIn, m, l] (App (App (App (Var 1) (Var 2)) (Var 3)) (Var 0)))
  --         (Clo [epsBelow, l] (App (App (Var 1) (Var 2)) (Var 0)))
  --         x
  mutual
    epsIn : Tree → Bool
    epsIn x = if isEps x then m (memberOf x) else descendingEps x

    descendingEps : Tree → Bool
    descendingEps (atom s) = atom s == Nil
    descendingEps (x ∙ xs) = both (epsIn x) (both (boundedBy epsBelow x xs) (descendingEps xs))

  -- notation veblenMember(m, l) := listsOf(epsMember(m, l), epsOrder(l))
  veblenMember : Tree → Bool
  veblenMember = isDescending epsIn epsBelow

  -- notation veblenOrder(l) := lexOf(epsOrder(l))
  veblenOrder : Tree → Tree → Bool
  veblenOrder = lexBelow epsBelow

  lexEps-is : ∀ x y → lexEps x y ≡ lexBelow epsBelow x y
  lexEps-is x (atom _) = refl
  lexEps-is (atom _) (y ∙ ys) = refl
  lexEps-is (x ∙ xs) (y ∙ ys) =
    cong (λ r → if epsBelow x y then true else (if x == y then r else false)) (lexEps-is xs ys)

  descendingEps-is : ∀ x → descendingEps x ≡ isDescending epsIn epsBelow x
  descendingEps-is (atom _) = refl
  descendingEps-is (x ∙ xs) =
    cong (λ r → both (epsIn x) (both (boundedBy epsBelow x xs) r)) (descendingEps-is xs)

  epsBelow-is : ∀ x y →
    epsBelow x y ≡
      (if isEps x
        then
          (if isEps y
            then l (memberOf x) (memberOf y)
            else
              (case′ y (λ e rest → if epsBelow x e then true else (if x == e then isAPair rest else false))
                       false))
        else
          (if isEps y
            then case′ x (λ e rest → epsBelow e y) true
            else lexBelow epsBelow x y))
  epsBelow-is x y =
    cong₃ (λ u v w → if isEps x
                        then (if isEps y then l (memberOf x) (memberOf y) else u)
                        else (if isEps y then v else w))
          (first y) (rest x) (lexEps-is x y)
    where
      first : ∀ y → epsBelowFirst x y ≡
                    case′ y (λ e rest → if epsBelow x e then true else (if x == e then isAPair rest else false)) false
      first (atom _) = refl
      first (_ ∙ _) = refl
      rest : ∀ x → firstBelowEps x y ≡ case′ x (λ e rest → epsBelow e y) true
      rest (atom _) = refl
      rest (_ ∙ _) = refl

private
  if-≡ : ∀ {A : Set} {c} {x y : A} → c ≡ true → (if c then x else y) ≡ x
  if-≡ refl = refl

  if-≢ : ∀ {A : Set} {c} {x y : A} → c ≡ false → (if c then x else y) ≡ y
  if-≢ refl = refl

-- ε_c, as a term.
εᶠ : T → T
εᶠ = φᵛ φ⟨ 𝟎 , 𝟎 ⟩

-- ε_c is ω^(ε_c), one term.
ε-is : ∀ c → φ⟨ base (εᶠ c) , exponent (εᶠ c) ⟩ ≡ εᶠ c
ε-is c = trans (power-is (εᶠ c)) (φᵛ-fixed {a₁ = φ⟨ 𝟎 , 𝟎 ⟩} {b₁ = c} zero<)

-- The reading.

module Notations {m l} (r : Reading m l) where
  open Programs m l
  open Reading r renaming
    (read to ι; normal to ι-normal; injective to ι-injective; keeps to ι-keeps; reflects to ι-reflects)

  mutual
    -- An exponent: Eps b stands for ε_b, a notation for itself.
    E : Tree → T
    E x = if isEps x then εᶠ (ι (memberOf x)) else N x

    -- A notation: the sum of ω to the power of each of its exponents.
    N : Tree → T
    N (atom _) = 𝟎
    N (x ∙ xs) = φ⟨ base (E x) , exponent (E x) ⟩+ N xs

  record Exp (x : Tree) : Set where
    constructor exp
    field accepted : epsIn x ≡ true

  record Notation (t : Tree) : Set where
    constructor notation
    field accepted : descendingEps t ≡ true

  data Kind (x : Tree) : Set where
    an-ε : isEps x ≡ true → m (memberOf x) ≡ true → E x ≡ εᶠ (ι (memberOf x)) → Kind x
    listed : isEps x ≡ false → Notation x → E x ≡ N x → Kind x

  kind : ∀ {x} → Exp x → Kind x
  kind {x} (exp e) with decide (isEps x)
  ... | inj₁ b = an-ε b (if-true b e) (if-≡ b)
  ... | inj₂ b = listed b (notation (if-false b e)) (if-≢ b)

  entries : ∀ {x xs} → Notation (x ∙ xs) → Exp x × (boundedBy epsBelow x xs ≡ true) × Notation xs
  entries {x} {xs} (notation e) with both-true (epsIn x) e
  ... | ex , e′ with both-true (boundedBy epsBelow x xs) e′
  ...   | bx , dxs = exp ex , bx , notation dxs

  private
    -- An ε-number as the term ω^(ε_b).
    as-power : ∀ {x} → E x ≡ εᶠ (ι (memberOf x)) → φ⟨ base (E x) , exponent (E x) ⟩ ≡ E x
    as-power {x} q = subst (λ z → φ⟨ base z , exponent z ⟩ ≡ z) (sym q) (ε-is (ι (memberOf x)))

    nonzero : ∀ {t} → Notation t → isAPair t ≡ true → 𝟎 <ᵛ N t
    nonzero {atom _} _ ()
    nonzero {_ ∙ _} _ _ = zero<

  -- What the comparison says is so of what is read.

  E-sound : ∀ {x y} → Exp x → Exp y → epsBelow x y ≡ true → E x <ᵛ E y
  N-sound : ∀ {s t} → Notation s → Notation t → lexEps s t ≡ true → N s <ᵛ N t

  E-sound {x} {y} ex ey e with kind ex | kind ey
  ... | an-ε bx mx Ex | an-ε by my Ey =
    subst₂ _<ᵛ_ (sym Ex) (sym Ey) (φᵛ-mono₂ (ι-keeps mx my (if-true by (if-true bx e))))
  ... | an-ε bx mx Ex | listed by ny Ey =
    subst (_<ᵛ E y) (as-power {x} Ex)
      (subst (_ <ᵛ_) (sym Ey) (first y ny (if-false by (if-true bx e))))
    where
      first : ∀ y → Notation y → epsBelowFirst x y ≡ true → φ⟨ base (E x) , exponent (E x) ⟩ <ᵛ N y
      first (atom _) _ ()
      first (e′ ∙ rest) ny f with entries ny | decide (epsBelow x e′)
      ... | ee , _ , _ | inj₁ p = head< (power-mono (E-sound ex ee p))
      ... | _ , _ , nr | inj₂ p with decide (x == e′)
      ...   | inj₂ q with () ← if-false q (if-false p f)
      ...   | inj₁ q with same {x} {e′} q
      ...     | refl = tail< (nonzero nr (if-true q (if-false p f)))
  ... | listed bx nx Ex | an-ε by my Ey =
    subst (_<ᵛ E y) (sym Ex)
      (subst (N x <ᵛ_) (as-power {y} Ey) (first x nx (if-true by (if-false bx e))))
    where
      first : ∀ x → Notation x → firstBelowEps x y ≡ true → N x <ᵛ φ⟨ base (E y) , exponent (E y) ⟩
      first (atom _) _ _ = zero<
      first (e′ ∙ rest) nx f with entries nx
      ... | ee , _ = head< (power-mono (E-sound ee ey f))
  ... | listed bx nx Ex | listed by ny Ey =
    subst₂ _<ᵛ_ (sym Ex) (sym Ey) (N-sound nx ny (if-false by (if-false bx e)))

  N-sound {s} {atom _} _ _ ()
  N-sound {atom _} {y ∙ t} _ _ _ = zero<
  N-sound {x ∙ s} {y ∙ t} ds dt e with entries ds | entries dt | decide (epsBelow x y)
  ... | ex , _ , _ | ey , _ , _ | inj₁ p = head< (power-mono (E-sound ex ey p))
  ... | _ , _ , ds′ | _ , _ , dt′ | inj₂ p with decide (x == y)
  ...   | inj₁ q =
    heads≡ (cong (λ z → base (E z)) (same {x} {y} q)) (cong (λ z → exponent (E z)) (same {x} {y} q))
           (N-sound ds′ dt′ (if-true q (if-false p e)))
  ...   | inj₂ q with () ← if-false q (if-false p e)

  -- Every notation is read in normal form.

  E-normal : ∀ {x} → Exp x → Normal (E x)
  N-normal : ∀ {t} → Notation t → Normal (N t)

  E-normal ex with kind ex
  ... | an-ε _ mx Ex = subst Normal (sym Ex) (φᵛ-normal one-normal (ι-normal mx))
  ... | listed _ nx Ex = subst Normal (sym Ex) (N-normal nx)

  N-normal {atom _} _ = V.𝟎
  N-normal {x ∙ xs} d with entries d
  ... | ex , bx , dxs with power-normal (E-normal ex)
  ...   | na , nb , u = φ⟨ na , nb ⟩+ N-normal dxs [ u , bound xs dxs bx ]
    where
      bound : ∀ xs → Notation xs → boundedBy epsBelow x xs ≡ true →
              lead (N xs) ≤ᵛ φ⟨ base (E x) , exponent (E x) ⟩
      bound (atom _) _ _ = 𝟎≤
      bound (y ∙ ys) dy b with entries dy | decide (y == x)
      ... | _ | inj₁ q = inj₂ (cong (λ z → φ⟨ base (E z) , exponent (E z) ⟩) (same {y} {x} q))
      ... | ey , _ | inj₂ q = inj₁ (head< (power-mono (E-sound ey ex (if-false q b))))

  -- Below ε_c, when the members are below c.

  module Below {c} (under : ∀ {b} → m b ≡ true → ι b <ᵛ c) where

    E-below : ∀ {x} → Exp x → E x <ᵛ εᶠ c
    N-below : ∀ {t} → Notation t → N t <ᵛ εᶠ c

    E-below ex with kind ex
    ... | an-ε _ mx Ex = subst (_<ᵛ εᶠ c) (sym Ex) (φᵛ-mono₂ (under mx))
    ... | listed _ nx Ex = subst (_<ᵛ εᶠ c) (sym Ex) (N-below nx)

    N-below {atom _} _ = subst (𝟎 <ᵛ_) (ε-is c) zero<
    N-below {x ∙ t} d with entries d
    ... | ex , _ = subst (N (x ∙ t) <ᵛ_) (ε-is c) (head< (power-mono (E-below ex)))

-- The theorems.

module _ {m l} (r : Reading m l) where
  open Programs m l
  open Notations r

  private
    from : ∀ t → veblenMember t ≡ true → Notation t
    from t d = notation (trans (descendingEps-is t) d)

  -- Every notation is read as an ordinal in normal form ...
  normal : ∀ {t} → veblenMember t ≡ true → Normal (N t)
  normal {t} d = N-normal (from t d)

  -- ... and one below another as a lesser one.
  sound : ∀ {s t} → veblenMember s ≡ true → veblenMember t ≡ true → veblenOrder s t ≡ true → N s <ᵛ N t
  sound {s} {t} ds dt e = N-sound (from s ds) (from t dt) (trans (lexEps-is s t) e)

  -- Below ε_c, when the members are below c.
  bounded : ∀ {c} → (∀ {b} → m b ≡ true → Reading.read r b <ᵛ c) →
            ∀ {t} → veblenMember t ≡ true → N t <ᵛ εᶠ c
  bounded under {t} d = Below.N-below under (from t d)

  -- So the order of all the notations is well-founded.
  wellFounded : WellFounded (λ (s t : Member veblenMember) → veblenOrder (written s) (written t) ≡ true)
  wellFounded s = down s (wf ⟨ N (written s) ∣ normal (accepted s) ⟩)
    where
      down : ∀ s → Acc V._<_ ⟨ N (written s) ∣ normal (accepted s) ⟩ →
             Acc (λ (s t : Member veblenMember) → veblenOrder (written s) (written t) ≡ true) s
      down s (acc rec) = acc λ {t} p → down t (rec (lt (sound (accepted t) (accepted s) p)))

-- Over the notations below ε₀, ε₀ is written as [Eps 0] and as [[Eps 0]]:
-- two notations, neither below the other, read alike.

module _ where
  open Programs isOrdinal precedes
  open Notations epsilon

  private
    once twice : Tree
    once = (atom "Eps" ∙ Nil) ∙ Nil
    twice = once ∙ Nil

  not-linear :
    (veblenMember once ≡ true) × (veblenMember twice ≡ true) × (once ≢ twice) ×
    (veblenOrder once twice ≡ false) × (veblenOrder twice once ≡ false) × (N once ≡ N twice)
  not-linear = refl , refl , (λ ()) , refl , refl , refl
