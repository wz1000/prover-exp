{-# OPTIONS --safe #-}

-- The notations of theories/Shared/Ordinals/epsilon.px over an order, read as ordinals,
-- and the ladder ε₀, ε₁, ε₂, ... of ladder.px.
--
-- Over an order (m, l), an exponent is a member u of the order, tagged
-- Base, or a notation, and a notation is a list of exponents, none
-- greater than the one before it. With the members read as ordinals below
-- c, a member stands for itself, a notation t as an exponent for c + t,
-- and a notation for the sum of ω to the power of each of its exponents.
-- That is a reading of the order of the notations, epsilonMember and
-- epsilonOrder (`epsilons`); if the members are read as exactly the
-- ordinals below c, the notations are read as exactly those below the
-- least ε-number above c (`epsilons-exactly`). So the n-th rung of
-- epsilonLadder is laid along ε_n (`ladder`).
module Shared.Denotation.DenoteEpsilon where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ⁿ_)
open import Data.Nat.Properties using (n<1+n; <-cmp)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Shared.Denotation.DenoteCantor as DenoteCantor using (isOrdinal; precedes)
open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Denotation.DenotePowers as DenotePowers
  using (power; base; exponent; power-is; power-mono; power-normal; power-reflect; power-injective
        ; logarithm; heads≡; split<; φ-injective; equal)
open import Shared.Denotation.DenoteTowers as DenoteTowers
  using (Order; OrderedAs; ordered; epsilon; epsilon-exactly; finᵛ; finᵛ-normal; finᵛ-mono; finᵛ-reflect
        ; finᵛ<ω; fin-onto; below-one; ωᵛ; finite)
open import Shared.Denotation.DenoteVeblen as DenoteVeblen using (Reading; Exactly)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil)
open import Shared.Ordinals.Veblen as Veblen
  using ( T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; zero<; head<; tail<; ⟨_,_⟩≺⟨_,_⟩; arg<; fst<; snd<
        ; _≤ᵛ_; _<ᵛ?_; heads; <ᵛ-trans; <ᵛ-≤ᵛ; ≤ᵛ-<ᵛ; <ᵛ-irrefl; <ᵛ-asym; <φ-snd; 𝟎≤; lead; lead≤
        ; Unfixed; sum; low; Normal; φ⟨_,_⟩+_[_,_]; O; ⟨_∣_⟩; term; lt; wf)
import Shared.Ordinals.Veblen as V
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (_⊕ᵛ_; ⊕-𝟎; ⊕-mono; ≤⊕ᵛ; ⊕-normal; ⊕-below; tail-below; φᵛ; ≤φᵛ; φ; 𝟙)
open import Shared.ProofTheory.VeblenElimination as VeblenElimination using (minus; ⊕-cancel)

-- theories/Shared/Ordinals/epsilon.px

-- def isBase = fun x -> case x of { Base :: u -> True ; _ -> False }
isBase : Tree → Bool
isBase (atom _) = false
isBase (t ∙ u) = if t == atom "Base" then true else false

-- def memberOf = fun x -> case x of { t :: u -> u ; _ -> x }
memberOf : Tree → Tree
memberOf (atom s) = atom s
memberOf (t ∙ u) = u

module Programs (m : Tree → Bool) (l : Tree → Tree → Bool) where

  -- def rec exponentBelow = fun l x y ->
  --   if isBase x
  --     then (if isBase y then l (memberOf x) (memberOf y) else True)
  --     else
  --       (if isBase y
  --         then False
  --         else lexBelow (Clo [exponentBelow, l] (App (App (Var 1) (Var 2)) (Var 0))) x y)
  --
  -- lexBelow (exponentBelow l) is written out as lexExp; exponentBelow-is
  -- states the program as written.
  mutual
    exponentBelow : Tree → Tree → Bool
    exponentBelow x y =
      if isBase x
        then (if isBase y then l (memberOf x) (memberOf y) else true)
        else (if isBase y then false else lexExp x y)

    lexExp : Tree → Tree → Bool
    lexExp a (atom _) = false
    lexExp (atom _) (y ∙ ys) = true
    lexExp (x ∙ xs) (y ∙ ys) = if exponentBelow x y then true else (if x == y then lexExp xs ys else false)

  -- def rec exponentIn = fun m l x ->
  --   if isBase x
  --     then m (memberOf x)
  --     else
  --       isDescending
  --         (Clo [exponentIn, m, l] (App (App (App (Var 1) (Var 2)) (Var 3)) (Var 0)))
  --         (Clo [exponentBelow, l] (App (App (Var 1) (Var 2)) (Var 0)))
  --         x
  --
  -- isDescending (exponentIn m l) (exponentBelow l) is written out as
  -- descendingExp; exponentIn-is states the program as written.
  mutual
    exponentIn : Tree → Bool
    exponentIn x = if isBase x then m (memberOf x) else descendingExp x

    descendingExp : Tree → Bool
    descendingExp (atom s) = atom s == Nil
    descendingExp (x ∙ xs) = both (exponentIn x) (both (boundedBy exponentBelow x xs) (descendingExp xs))

  -- notation epsilonMember(m, l) := listsOf(expMember(m, l), expOrder(l))
  epsilonMember : Tree → Bool
  epsilonMember = isDescending exponentIn exponentBelow

  -- notation epsilonOrder(l) := lexOf(expOrder(l))
  epsilonOrder : Tree → Tree → Bool
  epsilonOrder = lexBelow exponentBelow

  lexExp-is : ∀ x y → lexExp x y ≡ lexBelow exponentBelow x y
  lexExp-is x (atom _) = refl
  lexExp-is (atom _) (y ∙ ys) = refl
  lexExp-is (x ∙ xs) (y ∙ ys) =
    cong (λ r → if exponentBelow x y then true else (if x == y then r else false)) (lexExp-is xs ys)

  descendingExp-is : ∀ x → descendingExp x ≡ isDescending exponentIn exponentBelow x
  descendingExp-is (atom _) = refl
  descendingExp-is (x ∙ xs) =
    cong (λ r → both (exponentIn x) (both (boundedBy exponentBelow x xs) r)) (descendingExp-is xs)

  exponentBelow-is : ∀ x y →
    exponentBelow x y ≡
      (if isBase x
        then (if isBase y then l (memberOf x) (memberOf y) else true)
        else (if isBase y then false else lexBelow exponentBelow x y))
  exponentBelow-is x y =
    cong (λ r → if isBase x then (if isBase y then l (memberOf x) (memberOf y) else true)
                 else (if isBase y then false else r))
         (lexExp-is x y)

  exponentIn-is : ∀ x →
    exponentIn x ≡ (if isBase x then m (memberOf x) else isDescending exponentIn exponentBelow x)
  exponentIn-is x = cong (λ r → if isBase x then m (memberOf x) else r) (descendingExp-is x)

private
  if-≡ : ∀ {A : Set} {c} {x y : A} → c ≡ true → (if c then x else y) ≡ x
  if-≡ refl = refl

  if-≢ : ∀ {A : Set} {c} {x y : A} → c ≡ false → (if c then x else y) ≡ y
  if-≢ refl = refl

  tagged : ∀ {x} → isBase x ≡ true → x ≡ atom "Base" ∙ memberOf x
  tagged {atom _} ()
  tagged {t ∙ u} e with decide (t == atom "Base")
  ... | inj₁ q = cong (_∙ u) (same q)
  ... | inj₂ q with () ← if-false q e

  antisymmetric : ∀ {x y} → x ≤ᵛ y → y ≤ᵛ x → x ≡ y
  antisymmetric (inj₂ e) _ = e
  antisymmetric (inj₁ _) (inj₂ e) = sym e
  antisymmetric (inj₁ p) (inj₁ q) = ⊥-elim (<ᵛ-asym p q)

  power-fixed : ∀ {a b} → 𝟎 <ᵛ a → power φ⟨ a , b ⟩ ≡ (a , b)
  power-fixed {a} p with 𝟎 <ᵛ? a
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p p)

  -- ω^f is f itself only when f is φ(a, b) with 0 < a.
  base-zero : ∀ f → base f ≡ 𝟎 → exponent f ≡ f
  base-zero 𝟎 _ = refl
  base-zero φ⟨ a₁ , b₁ ⟩ e with 𝟎 <ᵛ? a₁
  ... | yes p = ⊥-elim (<ᵛ-irrefl 𝟎 (subst (𝟎 <ᵛ_) e p))
  ... | no _ = refl
  base-zero (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) _ = refl

  zero-or-above : ∀ a → a ≡ 𝟎 ⊎ 𝟎 <ᵛ a
  zero-or-above 𝟎 = inj₁ refl
  zero-or-above (φ⟨ _ , _ ⟩+ _) = inj₂ zero<

-- φ(a, b), with 0 < a, is the least ε-number above c.
record LeastAbove (c a b : T) : Set where
  field
    normal : Normal φ⟨ a , b ⟩
    positive : 𝟎 <ᵛ a
    above : c <ᵛ φ⟨ a , b ⟩
    least : ∀ {a′ b′} → Normal φ⟨ a′ , b′ ⟩ → 𝟎 <ᵛ a′ → c <ᵛ φ⟨ a′ , b′ ⟩ → φ⟨ a , b ⟩ ≤ᵛ φ⟨ a′ , b′ ⟩

-- The reading of the notations.

module Notations {m l} (r : Reading m l) {c} (nc : Normal c)
                 (under : ∀ {u} → m u ≡ true → Reading.read r u <ᵛ c) where
  open Programs m l
  open Reading r renaming
    (read to ι; normal to ι-normal; injective to ι-injective; keeps to ι-keeps; reflects to ι-reflects)

  mutual
    -- An exponent: a member, tagged Base, stands for itself; a notation t
    -- for c + t.
    E : Tree → T
    E x = if isBase x then ι (memberOf x) else c ⊕ᵛ N x

    -- A notation: the sum of ω to the power of each of its exponents.
    N : Tree → T
    N (atom _) = 𝟎
    N (x ∙ xs) = φ⟨ base (E x) , exponent (E x) ⟩+ N xs

  record Exp (x : Tree) : Set where
    constructor exp
    field accepted : exponentIn x ≡ true

  record Notation (t : Tree) : Set where
    constructor notation
    field accepted : descendingExp t ≡ true

  data Kind (x : Tree) : Set where
    based : isBase x ≡ true → m (memberOf x) ≡ true → E x ≡ ι (memberOf x) → Kind x
    listed : isBase x ≡ false → Notation x → E x ≡ c ⊕ᵛ N x → Kind x

  kind : ∀ {x} → Exp x → Kind x
  kind {x} (exp e) with decide (isBase x)
  ... | inj₁ b = based b (if-true b e) (if-≡ b)
  ... | inj₂ b = listed b (notation (if-false b e)) (if-≢ b)

  entries : ∀ {x xs} → Notation (x ∙ xs) → Exp x × (boundedBy exponentBelow x xs ≡ true) × Notation xs
  entries {x} {xs} (notation e) with both-true (exponentIn x) e
  ... | ex , e′ with both-true (boundedBy exponentBelow x xs) e′
  ...   | bx , dxs = exp ex , bx , notation dxs

  -- A notation is no member tagged Base.
  untagged : ∀ {t} → Notation t → isBase t ≡ false
  untagged {atom _} _ = refl
  untagged {atom s ∙ _} d with decide (atom s == atom "Base")
  ... | inj₂ q = if-≢ q
  ... | inj₁ q with entries d
  ...   | exp e , _ with same {atom s} {atom "Base"} q
  ...     | refl with () ← e
  untagged {(_ ∙ _) ∙ _} _ = refl

  -- What the comparison says is so of what is read.

  E-sound : ∀ {x y} → Exp x → Exp y → exponentBelow x y ≡ true → E x <ᵛ E y
  N-sound : ∀ {s t} → Notation s → Notation t → lexExp s t ≡ true → N s <ᵛ N t

  E-sound {x} {y} ex ey e with kind ex | kind ey
  ... | based bx mx Ex | based by my Ey =
    subst₂ _<ᵛ_ (sym Ex) (sym Ey) (ι-keeps mx my (if-true by (if-true bx e)))
  ... | based bx mx Ex | listed by _ Ey =
    subst₂ _<ᵛ_ (sym Ex) (sym Ey) (<ᵛ-≤ᵛ (under mx) (≤⊕ᵛ c (N y)))
  ... | listed bx _ _ | based by _ _ with () ← if-true by (if-false bx e)
  ... | listed bx nx Ex | listed by ny Ey =
    subst₂ _<ᵛ_ (sym Ex) (sym Ey) (⊕-mono c (N-sound nx ny (if-false by (if-false bx e))))

  N-sound {s} {atom _} _ _ ()
  N-sound {atom _} {y ∙ t} _ _ _ = zero<
  N-sound {x ∙ s} {y ∙ t} ds dt e with entries ds | entries dt | decide (exponentBelow x y)
  ... | ex , _ , _ | ey , _ , _ | inj₁ p = head< (power-mono (E-sound ex ey p))
  ... | _ , _ , ds′ | _ , _ , dt′ | inj₂ p with decide (x == y)
  ...   | inj₁ q =
    heads≡ (cong (λ z → base (E z)) (same {x} {y} q)) (cong (λ z → exponent (E z)) (same {x} {y} q))
           (N-sound ds′ dt′ (if-true q (if-false p e)))
  ...   | inj₂ q with () ← if-false q (if-false p e)

  -- In normal form.

  E-normal : ∀ {x} → Exp x → Normal (E x)
  N-normal : ∀ {t} → Notation t → Normal (N t)

  E-normal ex with kind ex
  ... | based _ mx Ex = subst Normal (sym Ex) (ι-normal mx)
  ... | listed _ nx Ex = subst Normal (sym Ex) (⊕-normal nc (N-normal nx))

  N-normal {atom _} _ = V.𝟎
  N-normal {x ∙ xs} d with entries d
  ... | ex , bx , dxs with power-normal (E-normal ex)
  ...   | na , nb , u = φ⟨ na , nb ⟩+ N-normal dxs [ u , bound xs dxs bx ]
    where
      bound : ∀ xs → Notation xs → boundedBy exponentBelow x xs ≡ true →
              lead (N xs) ≤ᵛ φ⟨ base (E x) , exponent (E x) ⟩
      bound (atom _) _ _ = 𝟎≤
      bound (y ∙ ys) dy b with entries dy | decide (y == x)
      ... | _ | inj₁ q = inj₂ (cong (λ z → φ⟨ base (E z) , exponent (E z) ⟩) (same {y} {x} q))
      ... | ey , _ | inj₂ q = inj₁ (head< (power-mono (E-sound ey ex (if-false q b))))

  -- One to one.

  private
    ⊕-injective : ∀ {y z} → Normal y → Normal z → c ⊕ᵛ y ≡ c ⊕ᵛ z → y ≡ z
    ⊕-injective {y} {z} ny nz e with V.compare ny nz
    ... | V.same q = q
    ... | V.less q = ⊥-elim (<ᵛ-irrefl _ (subst (c ⊕ᵛ y <ᵛ_) (sym e) (⊕-mono c q)))
    ... | V.more q = ⊥-elim (<ᵛ-irrefl _ (subst (c ⊕ᵛ z <ᵛ_) e (⊕-mono c q)))

    apart : ∀ {u y} → m u ≡ true → ι u ≢ c ⊕ᵛ y
    apart {u} {y} mu e = <ᵛ-irrefl _ (subst (ι u <ᵛ_) (sym e) (<ᵛ-≤ᵛ (under mu) (≤⊕ᵛ c y)))

  E-injective : ∀ {x y} → Exp x → Exp y → E x ≡ E y → x ≡ y
  N-injective : ∀ {s t} → Notation s → Notation t → N s ≡ N t → s ≡ t

  E-injective ex ey e with kind ex | kind ey
  ... | based bx mx Ex | based by my Ey =
    trans (tagged bx) (trans (cong (atom "Base" ∙_) (ι-injective mx my (trans (sym Ex) (trans e Ey))))
                             (sym (tagged by)))
  ... | based _ mx Ex | listed _ _ Ey = ⊥-elim (apart mx (trans (sym Ex) (trans e Ey)))
  ... | listed _ _ Ex | based _ my Ey = ⊥-elim (apart my (trans (sym Ey) (trans (sym e) Ex)))
  ... | listed _ nx Ex | listed _ ny Ey =
    N-injective nx ny (⊕-injective (N-normal nx) (N-normal ny) (trans (sym Ex) (trans e Ey)))

  N-injective {atom s} {atom t} (notation ds) (notation dt) _ =
    trans (same {atom s} {Nil} ds) (sym (same {atom t} {Nil} dt))
  N-injective {atom _} {_ ∙ _} _ _ ()
  N-injective {_ ∙ _} {atom _} _ _ ()
  N-injective {x ∙ s} {y ∙ t} ds dt e with entries ds | entries dt | φ-injective e
  ... | ex , _ , ds′ | ey , _ , dt′ | e₁ , e₂ , e₃ =
    cong₂ _∙_ (E-injective ex ey (power-injective (E-normal ex) (E-normal ey) e₁ e₂)) (N-injective ds′ dt′ e₃)

  -- What is so of what is read, the comparison says.

  E-complete : ∀ {x y} → Exp x → Exp y → E x <ᵛ E y → exponentBelow x y ≡ true
  N-complete : ∀ {s t} → Notation s → Notation t → N s <ᵛ N t → lexExp s t ≡ true

  E-complete {x} {y} ex ey p with kind ex | kind ey
  ... | based bx mx Ex | based by my Ey = by-then bx (by-then by (ι-reflects mx my (subst₂ _<ᵛ_ Ex Ey p)))
  ... | based bx _ _ | listed by _ _ = by-then bx (by-else by refl)
  ... | listed bx _ Ex | based by my Ey =
    ⊥-elim (<ᵛ-irrefl c (≤ᵛ-<ᵛ (≤⊕ᵛ c (N x)) (<ᵛ-trans (subst₂ _<ᵛ_ Ex Ey p) (under my))))
  ... | listed bx nx Ex | listed by ny Ey =
    by-else bx (by-else by (N-complete nx ny (⊕-cancel c (N-normal nx) (N-normal ny) (subst₂ _<ᵛ_ Ex Ey p))))

  N-complete {s} {atom _} _ _ ()
  N-complete {atom _} {y ∙ t} _ _ _ = refl
  N-complete {x ∙ s} {y ∙ t} ds dt p with entries ds | entries dt | split< p
  ... | ex , _ , _ | ey , _ , _ | inj₁ q =
    by-then (E-complete ex ey (power-reflect (E-normal ex) (E-normal ey) q)) refl
  ... | ex , _ , ds′ | ey , _ , dt′ | inj₂ (e₁ , e₂ , q) with decide (exponentBelow x y)
  ...   | inj₁ b = by-then b refl
  ...   | inj₂ b =
    by-else b (by-then (equal (E-injective ex ey (power-injective (E-normal ex) (E-normal ey) e₁ e₂)))
                       (N-complete ds′ dt′ q))

  -- Below the least ε-number above c.

  module Below {a b} (L : LeastAbove c a b) where
    open LeastAbove L renaming (normal to ne)

    private
      e-is : φ⟨ base φ⟨ a , b ⟩ , exponent φ⟨ a , b ⟩ ⟩ ≡ φ⟨ a , b ⟩
      e-is = cong (λ p → φ⟨ proj₁ p , proj₂ p ⟩) (power-fixed positive)

    E-below : ∀ {x} → Exp x → E x <ᵛ φ⟨ a , b ⟩
    N-below : ∀ {t} → Notation t → N t <ᵛ φ⟨ a , b ⟩

    E-below ex with kind ex
    ... | based _ mx Ex = subst (_<ᵛ φ⟨ a , b ⟩) (sym Ex) (<ᵛ-trans (under mx) above)
    ... | listed _ nx Ex = subst (_<ᵛ φ⟨ a , b ⟩) (sym Ex) (⊕-below above (N-below nx))

    N-below {atom _} _ = zero<
    N-below {x ∙ t} d with entries d
    ... | ex , _ = subst (N (x ∙ t) <ᵛ_) e-is (head< (power-mono (E-below ex)))

    bound-complete : ∀ {x s} → Exp x → Notation s →
                     lead (N s) ≤ᵛ φ⟨ base (E x) , exponent (E x) ⟩ → boundedBy exponentBelow x s ≡ true
    bound-complete {s = atom _} _ _ _ = refl
    bound-complete {x} {y ∙ s} ex ds le with entries ds | le
    ... | ey , _ | inj₂ e with φ-injective e
    ...   | e₁ , e₂ , _ = by-then (equal (E-injective ey ex (power-injective (E-normal ey) (E-normal ex) e₁ e₂))) refl
    bound-complete {x} {y ∙ s} ex ds le | ey , _ | inj₁ q with decide (y == x)
    ...   | inj₁ q′ = by-then q′ refl
    ...   | inj₂ q′ = by-else q′ (E-complete ey ex (power-reflect (E-normal ey) (E-normal ex) (heads q)))

    module Onto (onto-c : ∀ {y} → Normal y → y <ᵛ c → Σ Tree λ u → m u ≡ true × ι u ≡ y) where

      private
        f-below : ∀ {f r} → Normal f → φ⟨ base f , exponent f ⟩+ r <ᵛ φ⟨ a , b ⟩ → f <ᵛ φ⟨ a , b ⟩
        f-below {f} {r} nf p = power-reflect nf ne (heads (subst (φ⟨ base f , exponent f ⟩+ r <ᵛ_) (sym e-is) p))

        -- An ε-number f with c ≤ f below the least ε-number above c is c.
        is-c : ∀ {f} → Normal f → c ≤ᵛ f → f <ᵛ φ⟨ a , b ⟩ → f ≡ φ⟨ base f , exponent f ⟩ → c ≡ f
        is-c _ (inj₂ e) _ _ = e
        is-c {f} nf (inj₁ c<f) f<e fixed with power-normal nf | zero-or-above (base f)
        ... | _ , _ , _ | inj₁ z =
          ⊥-elim (<ᵛ-irrefl f (subst (f <ᵛ_) (sym fixed′) (<φ-snd f)))
          where
            fixed′ : f ≡ φ⟨ 𝟎 , f ⟩
            fixed′ = trans fixed (cong₂ (λ u v → φ⟨ u , v ⟩) z (base-zero f z))
        ... | na , nb , u | inj₂ pos =
          ⊥-elim (<ᵛ-irrefl f (<ᵛ-≤ᵛ f<e (subst (φ⟨ a , b ⟩ ≤ᵛ_) (sym fixed)
            (least (φ⟨ na , nb ⟩+ V.𝟎 [ u , 𝟎≤ ]) pos (subst (c <ᵛ_) fixed c<f)))))

      -- The exponent of a term φ(base f, exponent f) = ω^f of y.
      exponent-for : ∀ {f y} → Normal f → Normal y → f <ᵛ φ⟨ a , b ⟩ → φ⟨ base f , exponent f ⟩ ≤ᵛ y →
                     (∀ {t} → Normal t → t <ᵛ y → Σ Tree λ s → Notation s × N s ≡ t) →
                     Σ Tree λ x → Exp x × E x ≡ f
      exponent-for {f} {y} nf ny f<e fy below with f <ᵛ? c
      ... | yes f<c with onto-c nf f<c
      ...   | u , mu , eu = atom "Base" ∙ u , exp mu , eu
      exponent-for {f} {y} nf ny f<e fy below | no ¬f<c with f <ᵛ? y
      ... | yes f<y with minus nc nf (V.not< nf nc ¬f<c)
      ...   | t , nt , t≤f , f≡ with below nt (≤ᵛ-<ᵛ t≤f f<y)
      ...     | s , ns , Ns =
        s , exp (by-else (untagged ns) (Notation.accepted ns)) ,
        trans (if-≢ (untagged ns)) (trans (cong (c ⊕ᵛ_) Ns) (sym f≡))
      exponent-for {f} {y} nf ny f<e fy below | no ¬f<c | no ¬f<y =
        Nil , exp (self Nil) , trans (⊕-𝟎 c) (is-c nf (V.not< nf nc ¬f<c) f<e fixed)
        where
          f≤ω^f : f ≤ᵛ φ⟨ base f , exponent f ⟩
          f≤ω^f = subst (f ≤ᵛ_) (sym (power-is f)) (≤φᵛ 𝟎 f)

          fixed : f ≡ φ⟨ base f , exponent f ⟩
          fixed = antisymmetric f≤ω^f (V.≤ᵛ-trans fy (V.not< nf ny ¬f<y))

      onto : ∀ {y} → Normal y → y <ᵛ φ⟨ a , b ⟩ → Σ Tree λ t → Notation t × N t ≡ y
      onto ny p = go ny (wf ⟨ _ ∣ ny ⟩) p
        where
          go : ∀ {y} (ny : Normal y) → Acc V._<_ ⟨ y ∣ ny ⟩ → y <ᵛ φ⟨ a , b ⟩ →
               Σ Tree λ t → Notation t × N t ≡ y
          go V.𝟎 _ _ = Nil , notation (self Nil) , refl
          go n@(φ⟨ na , nb ⟩+ nr [ u , le ]) (acc rec) p with logarithm na nb u
          ... | f , nf , refl , refl
            with exponent-for nf n (f-below nf p) (lead≤ _) (λ nt q → go nt (rec (lt q)) (<ᵛ-trans q p))
               | go nr (rec (lt (tail-below n))) (<ᵛ-trans (tail-below n) p)
          ...   | x , ex , Ex | s , ns , refl =
            x ∙ s ,
            notation (both-intro (Exp.accepted ex)
              (both-intro (bound-complete ex ns (subst (λ z → lead (N s) ≤ᵛ φ⟨ base z , exponent z ⟩) (sym Ex) le))
                          (Notation.accepted ns))) ,
            cong (λ z → φ⟨ base z , exponent z ⟩+ N s) Ex

-- The theorems.

module _ {m l} where
  open Programs m l

  epsilons : (r : Reading m l) {c : T} → Normal c → (∀ {u} → m u ≡ true → Reading.read r u <ᵛ c) →
             Reading epsilonMember epsilonOrder
  epsilons r nc under = record
    { read = N
    ; normal = λ {t} d → N-normal (from t d)
    ; injective = λ {s} {t} ds dt → N-injective (from s ds) (from t dt)
    ; keeps = λ {s} {t} ds dt e → N-sound (from s ds) (from t dt) (trans (lexExp-is s t) e)
    ; reflects = λ {s} {t} ds dt p → trans (sym (lexExp-is s t)) (N-complete (from s ds) (from t dt) p)
    }
    where
      open Notations r nc under
      from : ∀ t → epsilonMember t ≡ true → Notation t
      from t d = notation (trans (descendingExp-is t) d)

  -- If the members are read as the ordinals below c, the notations are
  -- read as those below the least ε-number above c.
  epsilons-exactly : ∀ {r : Reading m l} {c a b} (nc : Normal c) (x : Exactly r c) → LeastAbove c a b →
                     Exactly (epsilons r nc (Exactly.bounded x)) φ⟨ a , b ⟩
  epsilons-exactly {r} nc x L = record
    { bounded = λ {t} d → N-below (notation (trans (descendingExp-is t) d))
    ; onto = λ n p → reached (onto n p)
    }
    where
      open Notations r nc (Exactly.bounded x)
      open Below L
      open Onto (Exactly.onto x)
      reached : ∀ {y} → Σ Tree (λ t → Notation t × N t ≡ y) → Σ Tree λ t → epsilonMember t ≡ true × N t ≡ y
      reached (t , notation d , q) = t , trans (sym (descendingExp-is t)) d , q

-- The ladder.

-- theories/Shared/Ordinals/ladder.px
--
-- def nextEpsilon = fun order ->
--   case order of
--     { [m, l] -> [listsOfIn (expMemberIn m l) (expOrderIn l), lexOfIn (expOrderIn l)]
--     ; _ -> order
--     }
--
-- def rec epsilonLadder = fun n ->
--   case n of { S :: k -> nextEpsilon (epsilonLadder k) ; _ -> [isOrdinal, precedes] }
--
-- The height, a list of n atoms S, is the number n here.
nextEpsilon : Order → Order
nextEpsilon (m , l) = Programs.epsilonMember m l , Programs.epsilonOrder m l

epsilonLadder : ℕ → Order
epsilonLadder zero = isOrdinal , precedes
epsilonLadder (suc k) = nextEpsilon (epsilonLadder k)

-- ε_n = φ(1, n).
εᵛ : ℕ → T
εᵛ n = φ⟨ φ⟨ 𝟎 , 𝟎 ⟩ , finᵛ n ⟩

ε : ℕ → O
ε n = φ 𝟙 (finite n)

ε-term : ∀ n → term (ε n) ≡ εᵛ n
ε-term zero = refl
ε-term (suc zero) = refl
ε-term (suc (suc n)) = refl

one-normal : Normal φ⟨ 𝟎 , 𝟎 ⟩
one-normal = φ⟨ V.𝟎 , V.𝟎 ⟩+ V.𝟎 [ V.zero , 𝟎≤ ]

ωᵛ-normal : Normal ωᵛ
ωᵛ-normal = φ⟨ V.𝟎 , one-normal ⟩+ V.𝟎 [ low (inj₂ refl) , 𝟎≤ ]

εᵛ-normal : ∀ n → Normal (εᵛ n)
εᵛ-normal n = φ⟨ one-normal , finᵛ-normal n ⟩+ V.𝟎 [ unfixed-fin n , 𝟎≤ ]
  where
    unfixed-fin : ∀ n → Unfixed φ⟨ 𝟎 , 𝟎 ⟩ (finᵛ n)
    unfixed-fin zero = V.zero
    unfixed-fin (suc zero) = low (inj₁ zero<)
    unfixed-fin (suc (suc n)) = sum

fin-below-φ : ∀ k {a b} → 𝟎 <ᵛ a → finᵛ k <ᵛ φ⟨ a , b ⟩
fin-below-φ zero _ = zero<
fin-below-φ (suc k) p = head< (fst< p zero<)

no-between : ∀ {n k} → n <ⁿ k → k <ⁿ suc n → ⊥
no-between {zero} {suc k} _ (s≤s ())
no-between {suc n} {suc k} (s≤s p) (s≤s q) = no-between p q

next-fin : ∀ n {b} → Normal b → finᵛ n <ᵛ b → finᵛ (suc n) ≤ᵛ b
next-fin n {b} nb p with b <ᵛ? ωᵛ
... | no q = inj₁ (<ᵛ-≤ᵛ (finᵛ<ω (suc n)) (V.not< nb ωᵛ-normal q))
... | yes q with fin-onto nb q
...   | k , refl with <-cmp (suc n) k
...     | tri< r _ _ = inj₁ (finᵛ-mono r)
...     | tri≈ _ refl _ = inj₂ refl
...     | tri> _ _ r = ⊥-elim (no-between (finᵛ-reflect p) r)

snd-below : ∀ {a b b′} → ⟨ a , b ⟩≺⟨ a , b′ ⟩ → b <ᵛ b′
snd-below {b = b} (arg< p) = <ᵛ-trans (<φ-snd b) p
snd-below {b = b} V.arg≡ = <φ-snd b
snd-below {a = a} (fst< p _) = ⊥-elim (<ᵛ-irrefl a p)
snd-below (snd< p) = p

-- ε_(n+1) is the least ε-number above ε_n.
least-above : ∀ n → LeastAbove (εᵛ n) φ⟨ 𝟎 , 𝟎 ⟩ (finᵛ (suc n))
least-above n = record
  { normal = εᵛ-normal (suc n)
  ; positive = zero<
  ; above = head< (snd< (finᵛ-mono (n<1+n n)))
  ; least = least
  }
  where
    least : ∀ {a′ b′} → Normal φ⟨ a′ , b′ ⟩ → 𝟎 <ᵛ a′ → εᵛ n <ᵛ φ⟨ a′ , b′ ⟩ →
            εᵛ (suc n) ≤ᵛ φ⟨ a′ , b′ ⟩
    least (φ⟨ na′ , nb′ ⟩+ _ [ _ , _ ]) pos p with V.compare na′ one-normal
    ... | V.less q = ⊥-elim (<ᵛ-irrefl 𝟎 (subst (𝟎 <ᵛ_) (below-one q) pos))
    ... | V.more q = inj₁ (head< (fst< q (fin-below-φ (suc n) pos)))
    ... | V.same refl with next-fin n nb′ (snd-below (heads p))
    ...   | inj₁ r = inj₁ (head< (snd< r))
    ...   | inj₂ e = inj₂ (cong (λ z → φ⟨ φ⟨ 𝟎 , 𝟎 ⟩ , z ⟩) e)

ladder-reading : ∀ n → Σ (Reading (proj₁ (epsilonLadder n)) (proj₂ (epsilonLadder n))) λ r → Exactly r (εᵛ n)
ladder-reading zero = epsilon , epsilon-exactly
ladder-reading (suc n) with ladder-reading n
... | r , x = epsilons r (εᵛ-normal n) (Exactly.bounded x) , epsilons-exactly (εᵛ-normal n) x (least-above n)

-- The n-th rung of the ladder, along ε_n: the orders of
-- transfinite_induction_up_to_every_epsilon_with_a_finite_index
-- (ladder.px).
ladder : ∀ n → OrderedAs (proj₁ (epsilonLadder n)) (proj₂ (epsilonLadder n)) (ε n)
ladder n = ordered (proj₁ (ladder-reading n)) (subst (Exactly _) (sym (ε-term n)) (proj₂ (ladder-reading n)))
