{-# OPTIONS --safe #-}

-- What the type predicates mean.
--
-- The types of a level are given by how two trees come to be the same
-- type, and with each such way a relation: when two trees are the same
-- member of it. The two are defined together, the relation by recursion
-- over the way, because a family of types is asked for only at the
-- members of its domain. The levels below come in as relations already
-- defined, so that all of this stays in `Set`.
--
-- The clauses of the predicates are true of this only because the
-- relations are symmetric and transitive, which is most of what is
-- proved here.
module Shared.Semantics.Types where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; n≤1+n; ≤∧≢⇒<; m<n⇒m<1+n) renaming (_≟_ to _≟ᴺ_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong) renaming (sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary using (Dec; yes; no)

open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Kernel.Syntax as Syntax

private
  variable
    A A′ B B′ C a a′ a″ b b′ c c′ d d′ f f′ f″ t t′ u v x x′ y y′ : Tree

Rel : Set₁
Rel = Tree → Tree → Set

infix 4 _·_⇓_

-- The function, applied to the argument, gives the result.
_·_⇓_ : Tree → Tree → Tree → Set
f · x ⇓ c = Σ[ k ∈ Tree ] Evalᵣ k Nil (CApp (CQuote f) (CQuote x)) c

⇓-deterministic : f · x ⇓ c → f · x ⇓ c′ → c ≡ c′
⇓-deterministic (_ , p) (_ , q) = deterministic p q

data Natural : Rel where
  zero : Natural Zero Zero
  succ : Natural a b → Natural (Succ a) (Succ b)

natural-sym : Natural a b → Natural b a
natural-sym zero = zero
natural-sym (succ m) = succ (natural-sym m)

natural-trans : Natural a b → Natural b c → Natural a c
natural-trans zero zero = zero
natural-trans (succ m) (succ m′) = succ (natural-trans m m′)

numeral-injective : ∀ {i j} → numeral i ≡ numeral j → i ≡ j
numeral-injective {zero} {zero} eq = refl
numeral-injective {suc i} {suc j} eq = cong suc (numeral-injective (rest eq))
  where
    rest : Succ a ≡ Succ b → a ≡ b
    rest refl = refl

-- Related, or the same tree: how the ends of an identity type are equal.
module Ends
  {R : Rel}
  (symmetric : ∀ {a b} → R a b → R b a)
  (transitive : ∀ {a b c} → R a b → R b c → R a c)
  where

  forth : R a a′ ⊎ a ≡ a′ → R b b′ ⊎ b ≡ b′ → R a b → R a′ b′
  forth (inj₁ l) (inj₁ r) e = transitive (symmetric l) (transitive e r)
  forth (inj₁ l) (inj₂ refl) e = transitive (symmetric l) e
  forth (inj₂ refl) (inj₁ r) e = transitive e r
  forth (inj₂ refl) (inj₂ refl) e = e

  back : R a a′ ⊎ a ≡ a′ → R b b′ ⊎ b ≡ b′ → R a′ b′ → R a b
  back (inj₁ l) (inj₁ r) e = transitive l (transitive e (symmetric r))
  back (inj₁ l) (inj₂ refl) e = transitive l e
  back (inj₂ refl) (inj₁ r) e = transitive e (symmetric r)
  back (inj₂ refl) (inj₂ refl) e = e

open Ends

-- Two families at an argument each: what they give there, and that the
-- two are the same type.
record At (R : Rel) (f f′ x y : Tree) : Set where
  constructor both
  field
    {left right} : Tree
    onˡ : f · x ⇓ left
    onʳ : f′ · y ⇓ right
    ty : R left right

open At

-- The types that bind: a domain and a family over it.
data Binder : String → Set where
  pi : Binder "Pi"
  isect : Binder "Isect"
  sigma : Binder "Sigma"
  set : Binder "Set"

-- An optional starting case for a self-returning intersection.
record Seed : Set₁ where
  field
    start : ℕ
    enabled : Set
    family : Tree
    repeats : enabled → ∀ i → family · i ⇓ TIsect TTree family
    relation : Rel
    symmetric : ∀ {a b} → relation a b → relation b a
    transitive : ∀ {a b c} → relation a b → relation b c → relation a c

  loop : Tree
  loop = TIsect TTree family

noSeed : Seed
noSeed = record
  { start = zero
  ; enabled = ⊥
  ; family = Nil
  ; repeats = λ ()
  ; relation = Natural
  ; symmetric = natural-sym
  ; transitive = natural-trans
  }

private
  delay : ℕ → ℕ → Seed → Seed
  delay zero n S = S
  delay (suc k) zero S = noSeed
  delay (suc k) (suc n) S = delay k n S

  persists : ∀ k {n m} S → n ≤ m → Seed.enabled (delay k n S) → delay k n S ≡ delay k m S
  persists zero S le ok = refl
  persists (suc k) {zero} S le ()
  persists (suc k) {suc n} S (s≤s le) = persists k S le

module Local (S : Seed) where
  open Seed S

  -- The types of level `n`, given those of each level below.
  module Level (n : ℕ) (Lower : ℕ → Rel) where
    mutual
      data Ty : Tree → Tree → Set where
        nat : Ty TNat TNat
        tree : Ty TTree TTree
        seed : enabled → Ty loop loop
        binder :
          ∀ {s} (k : Binder s) (pd : Ty d d′) (pf : Fam pd f f′)
          → Ty (atom s ∙ d ∙ f ∙ Nil) (atom s ∙ d′ ∙ f′ ∙ Nil)
        ident :
          (pt : Ty t t′)
          → El pt a a′ ⊎ a ≡ a′
          → El pt b b′ ⊎ b ≡ b′
          → Ty (TId t a b) (TId t′ a′ b′)
        univ : ∀ {l} i → i < n → l ≡ numeral i → Ty (TUniverse l) (TUniverse l)

      Fam : Ty d d′ → Tree → Tree → Set
      Fam pd f f′ = ∀ x y → El pd x y → At Ty f f′ x y

      El : Ty A B → Rel
      El nat a b = Natural a b
      El tree a b = a ≡ b
      El (seed _) = relation
      El (binder pi pd pf) a b =
        ∀ x y (e : El pd x y) → Σ[ u ∈ Tree ] Σ[ v ∈ Tree ] (a · x ⇓ u) × (b · y ⇓ v) × El (ty (pf x y e)) u v
      El (binder isect pd pf) a b = ∀ x y (e : El pd x y) → El (ty (pf x y e)) a b
      El (binder sigma pd pf) p q =
        Σ[ a ∈ Tree ]
          Σ[ a′ ∈ Tree ]
            Σ[ b ∈ Tree ]
              Σ[ b′ ∈ Tree ] (p ≡ a ∙ a′) × (q ≡ b ∙ b′) × (Σ[ e ∈ El pd a b ] El (ty (pf a b e)) a′ b′)
      El (binder set pd pf) a b = Σ[ e ∈ El pd a b ] Σ[ w ∈ Tree ] El (ty (pf a b e)) w w
      El (ident {a = a} {b = b} pt _ _) x y = (x ≡ TRefl) × (y ≡ TRefl) × El pt a b
      El (univ i _ _) a b = Lower i a b

    private
      intro : enabled → A ≡ loop → (p : Ty A B) → relation a b → El p a b
      intro ok refl (seed _) e = e
      intro ok refl (binder isect tree h) e x y r =
        let t = h x y r in intro ok (⇓-deterministic (onˡ t) (repeats ok x)) (ty t) e

      elim : enabled → A ≡ loop → (p : Ty A B) → El p a b → relation a b
      elim ok refl (seed _) e = e
      elim ok refl (binder isect tree h) e =
        let t = h Nil Nil refl in elim ok (⇓-deterministic (onˡ t) (repeats ok Nil)) (ty t) (e Nil Nil refl)

    -- Membership is of the type on the left: whatever it is the same as.
    mutual
      uv : (p : Ty A B) (q : Ty A B′) → El p a b → El q a b
      uv nat nat e = e
      uv tree tree e = e
      uv (seed ok) q = intro ok refl q
      uv p (seed ok) = elim ok refl p
      uv (binder pi pd pf) (binder pi qd qf) h x y e′ =
        let e = uv qd pd e′
            u , v , au , bv , m = h x y e
         in u , v , au , bv , atˡ (pf x y e) (qf x y e′) m
      uv (binder isect pd pf) (binder isect qd qf) h x y e′ =
        atˡ (pf x y (uv qd pd e′)) (qf x y e′) (h x y (uv qd pd e′))
      uv (binder sigma pd pf) (binder sigma qd qf) (a , a′ , b , b′ , l , r , e , m) =
        a , a′ , b , b′ , l , r , uv pd qd e , atˡ (pf a b e) (qf a b (uv pd qd e)) m
      uv (binder set pd pf) (binder set qd qf) (e , w , m) =
        uv pd qd e , w , atˡ (pf _ _ e) (qf _ _ (uv pd qd e)) m
      uv (ident pt _ _) (ident qt _ _) (l , r , e) = l , r , uv pt qt e
      uv (univ i _ eq) (univ j _ eq′) e with numeral-injective (≡-trans (≡-sym eq) eq′)
      ... | refl = e

      uv′ : (p : Ty A B) (q : Ty A′ B′) → A ≡ A′ → El p a b → El q a b
      uv′ p q refl = uv p q

      -- A family gives one type at an argument.
      atˡ : (r : At Ty f f′ x y) (r′ : At Ty f f″ x y′) → El (ty r) u v → El (ty r′) u v
      atˡ r r′ = uv′ (ty r) (ty r′) (⇓-deterministic (onˡ r) (onˡ r′))

    -- Given that the levels below are symmetric and transitive, so is this.
    module PER
      (lower-sym : ∀ i {a b} → Lower i a b → Lower i b a)
      (lower-trans : ∀ i {a b c} → Lower i a b → Lower i b c → Lower i a c)
      where

      mutual
        sym : Ty A B → Ty B A
        sym nat = nat
        sym tree = tree
        sym (seed ok) = seed ok
        sym (binder k pd pf) =
          binder k (sym pd) λ x y e′ →
            let r = pf y x (el-sym pd (sym-el⁻ pd e′))
             in both (onʳ r) (onˡ r) (sym (ty r))
        sym (ident pt ea eb) = ident (sym pt) (turn pt ea) (turn pt eb)
        sym (univ i lt eq) = univ i lt eq

        turn : (p : Ty A B) → El p a a′ ⊎ a ≡ a′ → El (sym p) a′ a ⊎ a′ ≡ a
        turn p (inj₁ e) = inj₁ (sym-el p (el-sym p e))
        turn p (inj₂ eq) = inj₂ (≡-sym eq)

        -- A type turned around has the members it had.
        sym-el : (p : Ty A B) → El p a b → El (sym p) a b
        sym-el nat e = e
        sym-el tree e = e
        sym-el (seed _) e = e
        sym-el (binder pi pd pf) h x y e′ =
          let e = sym-el⁻ pd e′
              u , v , au , bv , m = h x y e
           in u , v , au , bv , sym-el (ty (pf y x (el-sym pd e))) (cross pd pf e (el-sym pd e) m)
        sym-el (binder isect pd pf) h x y e′ =
          let e = sym-el⁻ pd e′
           in sym-el (ty (pf y x (el-sym pd e))) (cross pd pf e (el-sym pd e) (h x y e))
        sym-el (binder sigma pd pf) (a , a′ , b , b′ , l , r , e , m) =
          let e₀ = sym-el⁻ pd (sym-el pd e)
           in a
                , a′
                , b
                , b′
                , l
                , r
                , sym-el pd e
                , sym-el (ty (pf b a (el-sym pd e₀))) (cross pd pf e (el-sym pd e₀) m)
        sym-el (binder set pd pf) (e , w , m) =
          let e₀ = sym-el⁻ pd (sym-el pd e)
           in sym-el pd e , w , sym-el (ty (pf _ _ (el-sym pd e₀))) (cross pd pf e (el-sym pd e₀) m)
        sym-el (ident pt ea eb) (l , r , e) = l , r , sym-el pt (forth (el-sym pt) (el-trans pt) ea eb e)
        sym-el (univ i lt eq) e = e

        sym-el⁻ : (p : Ty A B) → El (sym p) a b → El p a b
        sym-el⁻ nat e = e
        sym-el⁻ tree e = e
        sym-el⁻ (seed _) e = e
        sym-el⁻ (binder pi pd pf) h x y e =
          let e₀ = sym-el⁻ pd (sym-el pd e)
              u , v , au , bv , m = h x y (sym-el pd e)
           in u , v , au , bv , cross pd pf (el-sym pd e₀) e (sym-el⁻ (ty (pf y x (el-sym pd e₀))) m)
        sym-el⁻ (binder isect pd pf) h x y e =
          let e₀ = sym-el⁻ pd (sym-el pd e)
           in cross pd pf (el-sym pd e₀) e (sym-el⁻ (ty (pf y x (el-sym pd e₀))) (h x y (sym-el pd e)))
        sym-el⁻ (binder sigma pd pf) (a , a′ , b , b′ , l , r , e′ , m) =
          let e = sym-el⁻ pd e′
           in a
                , a′
                , b
                , b′
                , l
                , r
                , e
                , cross pd pf (el-sym pd e) e (sym-el⁻ (ty (pf b a (el-sym pd e))) m)
        sym-el⁻ (binder set pd pf) (e′ , w , m) =
          let e = sym-el⁻ pd e′
           in e , w , cross pd pf (el-sym pd e) e (sym-el⁻ (ty (pf _ _ (el-sym pd e))) m)
        sym-el⁻ (ident pt ea eb) (l , r , e) =
          l , r , back (el-sym pt) (el-trans pt) ea eb (sym-el⁻ pt e)
        sym-el⁻ (univ i lt eq) e = e

        el-sym : (p : Ty A B) → El p a b → El p b a
        el-sym nat e = natural-sym e
        el-sym tree e = ≡-sym e
        el-sym (seed _) e = symmetric e
        el-sym (binder pi pd pf) h x y e =
          let e′ = el-sym pd e
              u , v , au , bv , m = h y x e′
           in v , u , bv , au , cross pd pf e′ e (el-sym (ty (pf y x e′)) m)
        el-sym (binder isect pd pf) h x y e = el-sym (ty (pf x y e)) (h x y e)
        el-sym (binder sigma pd pf) (a , a′ , b , b′ , l , r , e , m) =
          b , b′ , a , a′ , r , l , el-sym pd e , cross pd pf e (el-sym pd e) (el-sym (ty (pf a b e)) m)
        el-sym (binder set pd pf) (e , w , m) = el-sym pd e , w , cross pd pf e (el-sym pd e) m
        el-sym (ident pt _ _) (l , r , e) = r , l , e
        el-sym (univ i _ _) e = lower-sym i e

        el-trans : (p : Ty A B) → El p a b → El p b c → El p a c
        el-trans nat e e′ = natural-trans e e′
        el-trans tree e e′ = ≡-trans e e′
        el-trans (seed _) e e′ = transitive e e′
        el-trans (binder pi pd pf) h h′ x y e =
          let eyy = el-trans pd (el-sym pd e) e
              u , v , au , bv , m = h x y e
              v′ , w , bv′ , cw , m′ = h′ y y eyy
           in u
                , w
                , au
                , cw
                , el-trans′ (ty (pf x y e)) m (⇓-deterministic bv bv′) (atʳ (pf y y eyy) (pf x y e) m′)
        el-trans (binder isect pd pf) h h′ x y e = el-trans (ty (pf x y e)) (h x y e) (h′ x y e)
        el-trans
          (binder sigma pd pf)
          (a , a′ , b , b′ , refl , refl , e , m)
          (_ , _ , c , c′ , refl , refl , e′ , m′) =
          let e″ = el-trans pd e e′
           in a
                , a′
                , c
                , c′
                , refl
                , refl
                , e″
                , el-trans (ty (pf a c e″)) (atˡ (pf a b e) (pf a c e″) m) (atʳ (pf b c e′) (pf a c e″) m′)
        el-trans (binder set pd pf) (e , w , m) (e′ , _ , _) =
          el-trans pd e e′ , w , atˡ (pf _ _ e) (pf _ _ (el-trans pd e e′)) m
        el-trans (ident pt _ _) (l , _ , e) (_ , r , _) = l , r , e
        el-trans (univ i _ _) e e′ = lower-trans i e e′

        el-trans′ : (p : Ty A B) → El p a b → b ≡ b′ → El p b′ c → El p a c
        el-trans′ p e refl e′ = el-trans p e e′

        -- Membership is as much of the type on the right.
        uvʳ : (p : Ty A B) (q : Ty A′ B) → El p a b → El q a b
        uvʳ p q e = sym-el⁻ q (uv (sym p) (sym q) (sym-el p e))

        uvʳ′ : (p : Ty A B) (q : Ty A′ B′) → B ≡ B′ → El p a b → El q a b
        uvʳ′ p q refl = uvʳ p q

        atʳ : (r : At Ty f f′ x y) (r′ : At Ty f″ f′ x′ y) → El (ty r) u v → El (ty r′) u v
        atʳ r r′ = uvʳ′ (ty r) (ty r′) (⇓-deterministic (onʳ r) (onʳ r′))

        -- A family at two members of its domain, and at the two the other
        -- way around, is the same type.
        cross :
          (pd : Ty d d′) (pf : Fam pd f f′) (e : El pd x y) (e′ : El pd y x)
          → El (ty (pf x y e)) u v
          → El (ty (pf y x e′)) u v
        cross pd pf e e′ m =
          let exx = el-trans pd e e′
           in atʳ (pf _ _ exx) (pf _ _ e′) (atˡ (pf _ _ e) (pf _ _ exx) m)

      mutual
        trans : Ty A B → Ty B C → Ty A C
        trans nat nat = nat
        trans tree tree = tree
        trans (seed _) q = q
        trans p (seed _) = p
        trans (binder k pd pf) (binder _ qd qf) =
          binder k (trans pd qd) λ x y e →
            let e₁ = uv (trans pd qd) pd e
                r = pf x x (el-trans pd e₁ (el-sym pd e₁))
                r′ = qf x y (uv (sym pd) qd (sym-el pd e₁))
             in both (onˡ r) (onʳ r′) (trans′ (ty r) (ty r′) (⇓-deterministic (onʳ r) (onˡ r′)))
        trans (ident pt ea eb) (ident qt ea′ eb′) =
          ident (trans pt qt) (join pt qt ea ea′) (join pt qt eb eb′)
        trans (univ i lt eq) (univ _ _ _) = univ i lt eq

        trans′ : Ty A B → Ty B′ C → B ≡ B′ → Ty A C
        trans′ p q refl = trans p q

        join :
          (p : Ty A B) (q : Ty B C)
          → El p a a′ ⊎ a ≡ a′
          → El q a′ a″ ⊎ a′ ≡ a″
          → El (trans p q) a a″ ⊎ a ≡ a″
        join p q (inj₁ e) (inj₁ e′) =
          inj₁ (uv p (trans p q) (el-trans p e (sym-el⁻ p (uv q (sym p) e′))))
        join p q (inj₁ e) (inj₂ refl) = inj₁ (uv p (trans p q) e)
        join p q (inj₂ refl) (inj₁ e′) = inj₁ (uv p (trans p q) (sym-el⁻ p (uv q (sym p) e′)))
        join p q (inj₂ refl) (inj₂ refl) = inj₂ refl

      -- What is the same type as another is a type.
      lrefl : Ty A B → Ty A A
      lrefl p = trans p (sym p)

      member : (p : Ty A B) → El p a b → Σ[ q ∈ Ty A A ] El q a b
      member p e = lrefl p , uv p (lrefl p) e

module WithSeed (S : Seed) where
  current : ℕ → Seed
  current n = delay (Seed.start S) n S

  module Level (n : ℕ) = Local.Level (current n) n

  open Local.Level using (nat; tree; seed; binder; ident; univ)

  -- A type of a level is one of any level above that has the same levels
  -- below, and has the members it had.
  module Lift
    {n n′ : ℕ}
    {L L′ : ℕ → Rel}
    (le : n ≤ n′)
    (above : ∀ i → i < n → ∀ {a b} → L i a b → L′ i a b)
    (below : ∀ i → i < n → ∀ {a b} → L′ i a b → L i a b)
    where

    private
      module ₁ = Level n L
      module ₂ = Level n′ L′

      copy : ∀ {P Q} → P ≡ Q → Seed.enabled P →
        Local.Level.Ty Q n′ L′ (Seed.loop P) (Seed.loop P)
      copy refl ok = seed ok

      copy-up : ∀ {P Q} (eq : P ≡ Q) (ok : Seed.enabled P) →
        Seed.relation P a b → Local.Level.El Q n′ L′ (copy eq ok) a b
      copy-up refl _ e = e

      copy-down : ∀ {P Q} (eq : P ≡ Q) (ok : Seed.enabled P) →
        Local.Level.El Q n′ L′ (copy eq ok) a b → Seed.relation P a b
      copy-down refl _ e = e

      same : Seed.enabled (current n) → current n ≡ current n′
      same = persists (Seed.start S) S le

    mutual
      lift : ₁.Ty A B → ₂.Ty A B
      lift nat = nat
      lift tree = tree
      lift (seed ok) = copy (same ok) ok
      lift (binder k pd pf) =
        binder k (lift pd) λ x y e′ →
          let r = pf x y (lift-el⁻ pd e′)
           in both (onˡ r) (onʳ r) (lift (ty r))
      lift (ident pt ea eb) = ident (lift pt) (ends pt ea) (ends pt eb)
      lift (univ i lt eq) = univ i (≤-trans lt le) eq

      ends : (p : ₁.Ty A B) → ₁.El p a a′ ⊎ a ≡ a′ → ₂.El (lift p) a a′ ⊎ a ≡ a′
      ends p (inj₁ e) = inj₁ (lift-el p e)
      ends p (inj₂ eq) = inj₂ eq

      lift-el : (p : ₁.Ty A B) → ₁.El p a b → ₂.El (lift p) a b
      lift-el nat e = e
      lift-el tree e = e
      lift-el (seed ok) e = copy-up (same ok) ok e
      lift-el (binder pi pd pf) h x y e′ =
        let e = lift-el⁻ pd e′
            u , v , au , bv , m = h x y e
         in u , v , au , bv , lift-el (ty (pf x y e)) m
      lift-el (binder isect pd pf) h x y e′ =
        lift-el (ty (pf x y (lift-el⁻ pd e′))) (h x y (lift-el⁻ pd e′))
      lift-el (binder sigma pd pf) (a , a′ , b , b′ , l , r , e , m) =
        let e₀ = lift-el⁻ pd (lift-el pd e)
         in a
              , a′
              , b
              , b′
              , l
              , r
              , lift-el pd e
              , lift-el (ty (pf a b e₀)) (₁.atˡ (pf a b e) (pf a b e₀) m)
      lift-el (binder set pd pf) (e , w , m) =
        let e₀ = lift-el⁻ pd (lift-el pd e)
         in lift-el pd e , w , lift-el (ty (pf _ _ e₀)) (₁.atˡ (pf _ _ e) (pf _ _ e₀) m)
      lift-el (ident pt _ _) (l , r , e) = l , r , lift-el pt e
      lift-el (univ i lt eq) e = above i lt e

      lift-el⁻ : (p : ₁.Ty A B) → ₂.El (lift p) a b → ₁.El p a b
      lift-el⁻ nat e = e
      lift-el⁻ tree e = e
      lift-el⁻ (seed ok) e = copy-down (same ok) ok e
      lift-el⁻ (binder pi pd pf) h x y e =
        let e₀ = lift-el⁻ pd (lift-el pd e)
            u , v , au , bv , m = h x y (lift-el pd e)
         in u , v , au , bv , ₁.atˡ (pf x y e₀) (pf x y e) (lift-el⁻ (ty (pf x y e₀)) m)
      lift-el⁻ (binder isect pd pf) h x y e =
        let e₀ = lift-el⁻ pd (lift-el pd e)
         in ₁.atˡ (pf x y e₀) (pf x y e) (lift-el⁻ (ty (pf x y e₀)) (h x y (lift-el pd e)))
      lift-el⁻ (binder sigma pd pf) (a , a′ , b , b′ , l , r , e′ , m) =
        a , a′ , b , b′ , l , r , lift-el⁻ pd e′ , lift-el⁻ (ty (pf a b (lift-el⁻ pd e′))) m
      lift-el⁻ (binder set pd pf) (e′ , w , m) =
        lift-el⁻ pd e′ , w , lift-el⁻ (ty (pf _ _ (lift-el⁻ pd e′))) m
      lift-el⁻ (ident pt _ _) (l , r , e) = l , r , lift-el⁻ pt e
      lift-el⁻ (univ i lt eq) e = below i lt e

  -- The levels, each over those below it.

  private
    pick : {P : Set} → Dec P → Rel → Rel → Rel
    pick (yes _) R S = R
    pick (no _) R S = S

  -- The equal types of each level below a level.
  Lowers : ℕ → ℕ → Rel
  Lowers zero i a b = ⊥
  Lowers (suc n) i = pick (i ≟ᴺ n) (Level.Ty n (Lowers n)) (Lowers n i)

  mutual
    lowers-sym : ∀ n i {a b} → Lowers n i a b → Lowers n i b a
    lowers-sym (suc n) i with i ≟ᴺ n
    ... | yes _ = Level.PER.sym n (Lowers n) (lowers-sym n) (lowers-trans n)
    ... | no _ = lowers-sym n i

    lowers-trans : ∀ n i {a b c} → Lowers n i a b → Lowers n i b c → Lowers n i a c
    lowers-trans (suc n) i with i ≟ᴺ n
    ... | yes _ = Level.PER.trans n (Lowers n) (lowers-sym n) (lowers-trans n)
    ... | no _ = lowers-trans n i

  module OfLevel (n : ℕ) where
    open Level n (Lowers n) public
    open PER (lowers-sym n) (lowers-trans n) public

  lowers→ : ∀ {n i} → i < n → Lowers n i a b → OfLevel.Ty i a b
  lowers→ {n = suc n} {i = i} (s≤s le) e with i ≟ᴺ n
  ... | yes refl = e
  ... | no ne = lowers→ (≤∧≢⇒< le ne) e

  lowers← : ∀ {n i} → i < n → OfLevel.Ty i a b → Lowers n i a b
  lowers← {n = suc n} {i = i} (s≤s le) e with i ≟ᴺ n
  ... | yes refl = e
  ... | no ne = lowers← (≤∧≢⇒< le ne) e

  -- A type of a level is one of the next.
  module Next (n : ℕ) where
    open Lift
      {n}
      {suc n}
      {Lowers n}
      {Lowers (suc n)}
      (n≤1+n n)
      (λ i lt e → lowers← (m<n⇒m<1+n lt) (lowers→ lt e))
      (λ i lt e → lowers← lt (lowers→ (m<n⇒m<1+n lt) e))
      public

open WithSeed noSeed public
