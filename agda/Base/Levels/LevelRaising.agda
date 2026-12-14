{-# OPTIONS --safe #-}

open import Shared.ProofTheory.Closing as Closing using (Trees)

-- The raising hypothesis of `LevelKernel`, derived for every clause but
-- those that ask for the members of a domain other than Nat and Tree.
--
-- The clauses are written out: each is a disjunction whose disjuncts
-- give the arguments as patterns in their first equations. Where the
-- arguments are not those of a family of types, or of a member of Pi or
-- Isect, every disjunct that has a negative atom of level 0 is refuted by
-- an equation, and the others read the same at every stage for those
-- atoms. Where they are, the one disjunct that matches asks, at each pair
-- of trees, that what is a member of the domain at the stage above be one
-- at the stage of the hypothesis. A numeral is a member of Nat at every
-- stage, and a tree a member of Tree at every stage from 1, and nothing
-- else is; so for those domains that holds, and the hypothesis is left
-- only for the others.
module Base.Levels.LevelRaising (η : Trees) where

open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F; 7F; 8F; 9F)
open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Sum using (inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Base.Levels.LevelFormulas as LevelFormulas
open import Base.Levels.LevelKernel η
open import Base.Levels.LevelInstances η
import Shared.Kernel.Syntax as S
open S using (Tree)
import Shared.ProofTheory.Tait as T
open T using (Term; lift; _≟ᵀ_; lift-injective)
open import Shared.ProofTheory.Truth using (unlift)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; _≤_; le; ≤-<; <-≤; <⇒≤; ≤-refl; ≤-trans; _<?_; not<-≤)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic
  using (𝟘; 𝟙; ω; _⊕_; ω^⟨_⟩; ω^-mono; ω^-closed; <⊕𝟙; 𝟘≤; ≤⊕; ⊕-𝟎)

private
  variable
    m : ℕ

-- The clauses written out.

private
  Tˡ Mˡ : S.Pred
  Tˡ = S.SameType (+ 0)
  Mˡ = S.SameMember (+ 0)

  # : Fin m → Term m
  # = T.var

former : String → Term m → Term m → Term m
former s d f = T.atom s T.∙ (d T.∙ (f T.∙ Closing.nil))

private
  ident : Term m → Term m → Term m → Term m
  ident t a b = T.atom "Id" T.∙ (t T.∙ (a T.∙ (b T.∙ Closing.nil)))

  T⁺ : Term m → Term m → T.Form m
  T⁺ a b = T.pos Tˡ (a ∷ b ∷ [])

  M⁺ M⁻ : Term m → Term m → Term m → T.Form m
  M⁺ d a b = T.pos Mˡ (d ∷ a ∷ b ∷ [])
  M⁻ d a b = T.neg Mˡ (d ∷ a ∷ b ∷ [])

  ∃ⁿ : ∀ k → T.Form (k Data.Nat.+ m) → T.Form m
  ∃ⁿ 0 A = A
  ∃ⁿ (Data.Nat.suc k) A = ∃ⁿ k (T.ex A)

  app : Term m → Term m → Term m → T.Form m
  app f x r =
    T.ex (T.pos S.Evaluates
      (# 0F ∷ Closing.nil
        ∷ (T.atom "App" T.∙ ((T.atom "Quote" T.∙ (T.wk f T.∙ Closing.nil)) T.∙ ((T.atom "Quote" T.∙ (T.wk x T.∙ Closing.nil)) T.∙ Closing.nil)))
        ∷ T.wk r ∷ []))

-- Of SameType 0: the two arguments are the variables 1 and 0.

family : T.Form 6
family =
  T.all (T.all (T.or (M⁻ (# 5F) (# 1F) (# 0F))
    (T.ex (T.ex (T.and (app (# 6F) (# 3F) (# 1F)) (T.and (app (# 4F) (# 2F) (# 0F)) (T⁺ (# 1F) (# 0F))))))))

binder-body : String → T.Form 6
binder-body s =
  T.and (T.eq (# 5F) (former s (# 3F) (# 2F)))
    (T.and (T.eq (# 4F) (former s (# 1F) (# 0F))) (T.and (T⁺ (# 3F) (# 1F)) family))

binderᵀ : String → T.Form 2
binderᵀ s = T.ex (T.ex (T.ex (T.ex (binder-body s))))

private
  idᵀ : T.Form 2
  idᵀ = ∃ⁿ 6 (T.and (T.eq (# 7F) (ident (# 5F) (# 4F) (# 3F))) (T.and (T.eq (# 6F) (ident (# 2F) (# 1F) (# 0F))) rest))
    where
      rest : T.Form 8
      rest =
        T.and (T⁺ (# 5F) (# 2F))
          (T.and (T.or (M⁺ (# 5F) (# 4F) (# 1F)) (T.eq (# 4F) (# 1F))) (T.or (M⁺ (# 5F) (# 3F) (# 0F)) (T.eq (# 3F) (# 0F))))

C₂ : T.Form 2
C₂ =
  T.or (T.and (T.eq (# 1F) (T.atom "Nat")) (T.eq (# 0F) (T.atom "Nat")))
    (T.or (T.and (T.eq (# 1F) (T.atom "Tree")) (T.eq (# 0F) (T.atom "Tree")))
      (T.or (binderᵀ "Pi") (T.or (binderᵀ "Isect") (T.or (binderᵀ "Sigma") (T.or (binderᵀ "Set") idᵀ)))))

-- Of SameMember 0: the three arguments are the variables 2, 1 and 0.

member-body : String → T.Form 9 → T.Form 7
member-body s rest =
  T.and (T.eq (# 6F) (former s (# 3F) (# 2F)))
    (T.and (T.eq (# 5F) (# 1F))
      (T.and (T.eq (# 4F) (# 0F))
        (T.and (T⁺ (former s (# 3F) (# 2F)) (former s (# 3F) (# 2F)))
          (T.all (T.all (T.or (M⁻ (# 5F) (# 1F) (# 0F)) rest))))))

memberᴾ : String → T.Form 9 → T.Form 3
memberᴾ s rest = T.ex (T.ex (T.ex (T.ex (member-body s rest))))

pointwise everywhere : T.Form 9
pointwise =
  T.ex (T.ex (T.ex
    (T.and (app (# 7F) (# 4F) (# 2F))
      (T.and (app (# 6F) (# 4F) (# 1F)) (T.and (app (# 5F) (# 3F) (# 0F)) (M⁺ (# 2F) (# 1F) (# 0F)))))))
everywhere = T.ex (T.and (app (# 5F) (# 2F) (# 0F)) (M⁺ (# 0F) (# 4F) (# 3F)))

private
  sigmaᴹ setᴹ idᴹ zeroᴹ succᴹ treeᴹ : T.Form 3
  sigmaᴹ = ∃ⁿ 7 (T.and (T.eq (# 9F) Σdf) (T.and (T.eq (# 8F) (# 4F T.∙ # 3F)) (T.and (T.eq (# 7F) (# 2F T.∙ # 1F)) rest)))
    where
      Σdf : Term 10
      Σdf = former "Sigma" (# 6F) (# 5F)

      rest : T.Form 10
      rest = T.and (T⁺ Σdf Σdf) (T.and (M⁺ (# 6F) (# 4F) (# 2F)) (T.and (app (# 5F) (# 4F) (# 0F)) (M⁺ (# 0F) (# 3F) (# 1F))))
  setᴹ = ∃ⁿ 6 (T.and (T.eq (# 8F) Sdf) (T.and (T.eq (# 7F) (# 3F)) (T.and (T.eq (# 6F) (# 2F)) rest)))
    where
      Sdf : Term 9
      Sdf = former "Set" (# 5F) (# 4F)

      rest : T.Form 9
      rest = T.and (T⁺ Sdf Sdf) (T.and (M⁺ (# 5F) (# 3F) (# 2F)) (T.and (app (# 4F) (# 3F) (# 1F)) (M⁺ (# 1F) (# 0F) (# 0F))))
  idᴹ = ∃ⁿ 3 (T.and (T.eq (# 5F) Itab) (T.and (T.eq (# 4F) (T.atom "Refl")) (T.and (T.eq (# 3F) (T.atom "Refl")) rest)))
    where
      Itab : Term 6
      Itab = ident (# 2F) (# 1F) (# 0F)

      rest : T.Form 6
      rest = T.and (T⁺ Itab Itab) (M⁺ (# 2F) (# 1F) (# 0F))
  zeroᴹ = T.and (T.eq (# 2F) (T.atom "Nat")) (T.and (T.eq (# 1F) (T.atom "Z")) (T.eq (# 0F) (T.atom "Z")))
  succᴹ = ∃ⁿ 2 (T.and (T.eq (# 4F) (T.atom "Nat")) (T.and (T.eq (# 3F) (T.atom "S" T.∙ # 1F)) rest))
    where
      rest : T.Form 5
      rest = T.and (T.eq (# 2F) (T.atom "S" T.∙ # 0F)) (M⁺ (T.atom "Nat") (# 1F) (# 0F))
  treeᴹ = T.ex (T.and (T.eq (# 3F) (T.atom "Tree")) (T.and (T.eq (# 2F) (# 0F)) (T.eq (# 1F) (# 0F))))

C₃ : T.Form 3
C₃ =
  T.or zeroᴹ (T.or succᴹ (T.or treeᴹ (T.or (memberᴾ "Pi" pointwise) (T.or (memberᴾ "Isect" everywhere) (T.or sigmaᴹ (T.or setᴹ idᴹ))))))

-- They are the kernel's.

clauses₂-written : Clauses₂ ≡ C₂
clauses₂-written = refl

clauses₃-written : Clauses₃ ≡ C₃
clauses₃-written = refl

-- Trees, the families of types among them, and the members that ask for
-- the members of a domain.

former′ : String → Tree → Tree → Tree
former′ s d f = S.atom s S.∙ (d S.∙ (f S.∙ S.atom "Nil"))

data Binder : String → Set where
  pi : Binder "Pi"
  isect : Binder "Isect"
  sigma : Binder "Sigma"
  set : Binder "Set"

data Pointwise : String → Set where
  pi : Pointwise "Pi"
  isect : Pointwise "Isect"

-- The domains whose members are known at every stage.
data Base : Tree → Set where
  base-nat : Base (S.atom "Nat")
  base-tree : Base (S.atom "Tree")

-- The clauses for which the hypothesis is left.
data Hard : Kind → List (Term 0) → Set where
  type-hard :
    ∀ {s} → Binder s → ∀ d f d′ f′ → ¬ Base d → Hard type (lift (former′ s d f) ∷ lift (former′ s d′ f′) ∷ [])
  member-hard :
    ∀ {s} → Pointwise s → ∀ d f a b → ¬ Base d → Hard member (lift (former′ s d f) ∷ lift a ∷ lift b ∷ [])

RaisingAt : Kind → List (Term 0) → Set
RaisingAt k ts =
  ∀ δ₁ δ₂ γ θ → δ₁ ⊕ gap k ≤ δ₂ → δ₂ ≤ γ → δ₂ < θ
  → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ]
      ~ staged 𝟘 δ₁ (clause k ts) ∷ ~ staged (δ₁ ⊕ gap k) δ₂ (clause k ts) ∷ staged γ δ₂ (clause k ts) ∷ []

RaisingHard : Set
RaisingHard = ∀ k ts → Hard k ts → RaisingAt k ts

private
  _≟ᵗ_ : (x y : Tree) → Dec (x ≡ y)
  x ≟ᵗ y with lift {0} x ≟ᵀ lift y
  ... | yes e = yes (lift-injective e)
  ... | no nq = no λ e → nq (cong lift e)

  former-injective : ∀ {s d f s′ d′ f′} → former′ s d f ≡ former′ s′ d′ f′ → (s ≡ s′) × (d ≡ d′)
  former-injective refl = refl , refl

  data Formed : Tree → Set where
    formed : ∀ s d f → Formed (former′ s d f)
    unformed : ∀ {x} → (∀ {s d f} → x ≢ former′ s d f) → Formed x

  formed? : ∀ x → Formed x
  formed? (S.atom _) = unformed λ ()
  formed? ((_ S.∙ _) S.∙ _) = unformed λ ()
  formed? (S.atom _ S.∙ S.atom _) = unformed λ ()
  formed? (S.atom _ S.∙ (_ S.∙ S.atom _)) = unformed λ ()
  formed? (S.atom _ S.∙ (_ S.∙ (_ S.∙ (_ S.∙ _)))) = unformed λ ()
  formed? (S.atom s S.∙ (d S.∙ (f S.∙ S.atom n))) with n ≟ˢ "Nil"
  ... | yes refl = formed s d f
  ... | no nq = unformed λ { refl → nq refl }

  binder? : ∀ s → Dec (Binder s)
  binder? s with s ≟ˢ "Pi" | s ≟ˢ "Isect" | s ≟ˢ "Sigma" | s ≟ˢ "Set"
  ... | yes refl | _ | _ | _ = yes pi
  ... | no _ | yes refl | _ | _ = yes isect
  ... | no _ | no _ | yes refl | _ = yes sigma
  ... | no _ | no _ | no _ | yes refl = yes set
  ... | no a | no b | no c | no d = no λ { pi → a refl ; isect → b refl ; sigma → c refl ; set → d refl }

  pointwise? : ∀ s → Dec (Pointwise s)
  pointwise? s with s ≟ˢ "Pi" | s ≟ˢ "Isect"
  ... | yes refl | _ = yes pi
  ... | no _ | yes refl = yes isect
  ... | no a | no b = no λ { pi → a refl ; isect → b refl }

  base? : ∀ d → Dec (Base d)
  base? d with d ≟ᵗ S.atom "Nat" | d ≟ᵗ S.atom "Tree"
  ... | yes refl | _ = yes base-nat
  ... | no _ | yes refl = yes base-tree
  ... | no a | no b = no λ { base-nat → a refl ; base-tree → b refl }

  lift-unlift : (t : Term 0) → lift (unlift t) ≡ t
  lift-unlift (T.atom s) = refl
  lift-unlift (l T.∙ r) = cong₂ T._∙_ (lift-unlift l) (lift-unlift r)

-- The clauses at trees, as instances.

env₂ : Tree → Tree → Env 2
env₂ x y = ε ,, x ,, y

env₃ : Tree → Tree → Tree → Env 3
env₃ x y z = ε ,, x ,, y ,, z

clause₂ : ∀ x y → clause type (lift x ∷ lift y ∷ []) ≡ inst (env₂ x y) C₂
clause₂ x y = trans (cong (T.substᶠ (two (lift x) (lift y))) clauses₂-written) (inst-sub _ (env₂ x y) at C₂)
  where
    at : ∀ i → two (lift x) (lift y) i ≡ close (env₂ x y) i
    at zero = refl
    at (suc zero) = refl

clause₃ : ∀ x y z → clause member (lift x ∷ lift y ∷ lift z ∷ []) ≡ inst (env₃ x y z) C₃
clause₃ x y z =
  trans (cong (T.substᶠ (three (lift x) (lift y) (lift z))) clauses₃-written) (inst-sub _ (env₃ x y z) at C₃)
  where
    at : ∀ i → three (lift x) (lift y) (lift z) i ≡ close (env₃ x y z) i
    at zero = refl
    at (suc zero) = refl
    at (suc (suc zero)) = refl

-- A member of a domain at one stage, at another.

private
  module F = Following

  Leaf : O → O → O → Seq → Tree → Tree → Tree → Set
  Leaf κ n n′ Γ d a b =
    ⊢[ ω , κ ] pos (stage member n) (lift d ∷ lift a ∷ lift b ∷ []) ∷ neg (stage member n′) (lift d ∷ lift a ∷ lift b ∷ []) ∷ Γ

  -- A numeral is a member of Nat at every stage, and nothing else is.
  nat-leaf : ∀ {κ n n′ Γ} a b → Leaf κ n n′ Γ (S.atom "Nat") a b
  nat-leaf a b with numeral? (lift a) (lift b)
  ... | yes num = fact′ (nat , num) (here refl)
  ... | no ¬num = fiction′ (nat , ¬num) (there (here refl))

  -- A tree is a member of Tree at every stage from 1,
  tree-pos : ∀ a {β γ} → F.Pos β γ C₃ (env₃ (S.atom "Tree") a a)
  tree-pos a =
    F.pos-or-r (F.pos-or-r (F.pos-or-l (F.pos-ex a (F.pos-and (F.pos-eq refl) (F.pos-and (F.pos-eq refl) (F.pos-eq refl))))))

  -- and two different trees are not one member of it.
  tree-ref : ∀ a b → a ≢ b → ∀ {β γ} → F.Ref β γ C₃ (env₃ (S.atom "Tree") a b)
  tree-ref a b nq =
    F.ref-or (F.ref-and-l (F.ref-eq λ ()))
      (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))
        (F.ref-or (F.ref-ex λ c → same-tree c)
          (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))
            (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))
              (F.ref-or
                (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ →
                  F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))
                (F.ref-or
                  (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ →
                    F.ref-and-l (F.ref-eq λ ()))
                  (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))))))))
    where
      same-tree :
        ∀ c {β γ} → F.Ref β γ (T.and (T.eq (# 3F) (T.atom "Tree")) (T.and (T.eq (# 2F) (# 0F)) (T.eq (# 1F) (# 0F))))
          (env₃ (S.atom "Tree") a b ,, c)
      same-tree c with a ≟ᵗ c
      ... | no ac = F.ref-and-r (F.ref-and-l (F.ref-eq λ e → ac (lift-injective {u = a} {v = c} e)))
      ... | yes refl = F.ref-and-r (F.ref-and-r (F.ref-eq λ e → nq (sym (lift-injective {u = b} {v = a} e))))

  -- At stage 0 no atom that is not decided holds, so no clause that asks
  -- for a type does.
  zero-ref : ∀ s d f y z {δ} → δ ≤ 𝟘 → F.Ref 𝟘 δ C₃ (env₃ (former′ s d f) y z)
  zero-ref s d f y z {δ} δ0 =
    F.ref-or (F.ref-and-l (F.ref-eq λ ()))
      (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))
        (F.ref-or (F.ref-ex λ _ → F.ref-and-l (F.ref-eq λ ()))
          (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → a-type)
            (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → a-type)
              (F.ref-or
                (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → a-type)
                (F.ref-or (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → a-type)
                  (F.ref-ex λ _ → F.ref-ex λ _ → F.ref-ex λ _ → a-type)))))))
    where
      a-type :
        ∀ {m} {e₁ e₂ e₃ R : T.Form m} {a b : Term m} {ρ : Env m}
        → F.Ref 𝟘 δ (T.and e₁ (T.and e₂ (T.and e₃ (T.and (T⁺ a b) R)))) ρ
      a-type = F.ref-and-r (F.ref-and-r (F.ref-and-r (F.ref-and-l (F.ref-zero refl tt δ0))))

  tree-leaf-eq : ∀ {κ n n′ Γ} a → 𝟘 < n → Leaf κ n n′ Γ (S.atom "Tree") a a
  tree-leaf-eq {κ} a z =
    weaken (<⇒≤ (fin<ω (2 Data.Nat.+ k))) ≤-refl
      (fold′ {α₀ = fin (1 Data.Nat.+ k)} (λ ()) (pair 𝟘 𝟘 (le (inj₂ (⊕-𝟎 _))) z) (here refl) (<⊕𝟙 _)
        (both′ (here refl) (<⊕𝟙 _) (read 𝟘) (<⊕𝟙 _) (read (𝟘 ⊕ 𝟘))))
    where
      k = depth C₃

      read : ∀ β {Δ} → ⊢[ fin k , κ ] staged β 𝟘 (clause member (T.atom "Tree" ∷ lift a ∷ lift a ∷ [])) ∷ Δ
      read β {Δ} =
        subst (λ K → ⊢[ fin k , κ ] staged β 𝟘 K ∷ Δ) (sym (clause₃ (S.atom "Tree") a a)) (F.prove β 𝟘 (tree-pos a))

  tree-leaf-ne : ∀ {κ n n′ Γ} a b → a ≢ b → Leaf κ n n′ Γ (S.atom "Tree") a b
  tree-leaf-ne {κ} {n} {n′} {Γ} a b nq =
    weaken (<⇒≤ (fin<ω (2 Data.Nat.+ k))) ≤-refl
      (unfold′ (λ ()) (there (here refl)) (λ _ → fin (1 Data.Nat.+ k)) (λ _ → <⊕𝟙 _) λ P →
        left′ (here refl) (<⊕𝟙 _)
          (subst (λ K → ⊢[ fin k , κ ] ~ staged 𝟘 (lower P) K ∷ Δ P) (sym (clause₃ (S.atom "Tree") a b))
            (F.refute 𝟘 (lower P) (tree-ref a b nq))))
    where
      k = depth C₃

      ts : List (Term 0)
      ts = T.atom "Tree" ∷ lift a ∷ lift b ∷ []

      Δ : Pair member n′ → Seq
      Δ P = ~ unfolds-to member ts (lower P) (upper P) ∷ pos (stage member n) ts ∷ neg (stage member n′) ts ∷ Γ

  -- So for Nat and Tree, but for a member of Tree at stage 0, which is
  -- left to what is around.
  base-leaf : ∀ {d κ n n′ Γ} → Base d → (¬ 𝟘 < n → ⊢[ ω , κ ] Γ) → ∀ a b → Leaf κ n n′ Γ d a b
  base-leaf base-nat _ a b = nat-leaf a b
  base-leaf {n = n} base-tree back a b with a ≟ᵗ b
  ... | no nq = tree-leaf-ne a b nq
  ... | yes refl with 𝟘 <? n
  ...   | yes z = tree-leaf-eq a z
  ...   | no nz = wk (λ m′ → there (there m′)) (back nz)

  reorder : ∀ {A B C : SForm 0} → A ∷ B ∷ C ∷ [] ⊆ C ∷ A ∷ B ∷ []
  reorder (here e) = there (here e)
  reorder (there (here e)) = there (there (here e))
  reorder (there (there (here e))) = here e
  reorder (there (there (there ())))

-- The type atoms: every disjunct but those of a family of types reads the
-- same at the two stages; those are refuted unless both arguments are
-- of the family, and then the members of the domain are asked for.

module Typed (x y : Tree) (δ₁ δ₂ γ θ : O) (o : δ₁ ⊕ 𝟙 ≤ δ₂) (l : δ₂ ≤ γ) (u : δ₂ < θ) where

  K : T.Form 0
  K = inst (env₂ x y) C₂

  Γ₀ : Seq
  Γ₀ = ~ staged 𝟘 δ₁ K ∷ []

  Leaves : Set
  Leaves =
    ∀ {s} → Binder s → ∀ {d f d′ f′} → x ≡ former′ s d f → y ≡ former′ s d′ f′ → ∀ a b
    → Leaf ω^⟨ θ ⟩ (δ₁ ⊕ 𝟙) γ Γ₀ d a b

  open Raise (δ₁ ⊕ 𝟙) γ δ₂ Γ₀ ω^⟨ θ ⟩ using (Up; same; false; leaf; ands; ors; alls; exs; up; hgt; hgt-below)
  open Following (δ₁ ⊕ 𝟙) δ₂ using (ref-eq; ref-and-l; ref-and-r)

  module _ (L : Leaves) where

    binder-up : ∀ {s₀} → Binder s₀ → Up (binderᵀ s₀) (env₂ x y)
    binder-up {s₀} b = exs λ d → exs λ f → exs λ d′ → exs λ f′ → at d f d′ f′
      where
        at : ∀ d f d′ f′ → Up (binder-body s₀) (env₂ x y ,, d ,, f ,, d′ ,, f′)
        at d f d′ f′ with x ≟ᵗ former′ s₀ d f | y ≟ᵗ former′ s₀ d′ f′
        ... | no nq | _ = false (ref-and-l (ref-eq λ e → nq (lift-injective {u = x} {v = former′ s₀ d f} e)))
        ... | yes _ | no nq = false (ref-and-r (ref-and-l (ref-eq λ e → nq (lift-injective {u = y} {v = former′ s₀ d′ f′} e))))
        ... | yes e | yes e′ =
          ands (same refl) (ands (same refl) (ands (same refl)
            (alls λ a → alls λ c → ors (leaf (L b e e′ a c)) (same refl))))

    U : Up C₂ (env₂ x y)
    U =
      ors (same refl) (ors (same refl)
        (ors (binder-up pi) (ors (binder-up isect) (ors (binder-up sigma) (ors (binder-up set) (same refl))))))

    raise : ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ] ~ staged 𝟘 δ₁ K ∷ ~ staged (δ₁ ⊕ 𝟙) δ₂ K ∷ staged γ δ₂ K ∷ []
    raise = weaken (hgt-below C₂ (≤-< o u) u) ≤-refl (wk reorder (up {A = C₂} {ρ = env₂ x y} U))

-- The member atoms: every disjunct but those of Pi and Isect reads the
-- same; those are refuted unless the type is of the family, and then the
-- members of the domain are asked for.

module Membered (x y z : Tree) (δ₁ δ₂ γ θ : O) (o : δ₁ ⊕ 𝟘 ≤ δ₂) (l : δ₂ ≤ γ) (u : δ₂ < θ) where

  K : T.Form 0
  K = inst (env₃ x y z) C₃

  Γ₀ : Seq
  Γ₀ = ~ staged 𝟘 δ₁ K ∷ []

  Leaves : Set
  Leaves = ∀ {s} → Pointwise s → ∀ {d f} → x ≡ former′ s d f → ∀ a b → Leaf ω^⟨ θ ⟩ (δ₁ ⊕ 𝟘) γ Γ₀ d a b

  open Raise (δ₁ ⊕ 𝟘) γ δ₂ Γ₀ ω^⟨ θ ⟩ using (Up; same; false; leaf; ands; ors; alls; exs; up; hgt-below)
  open Following (δ₁ ⊕ 𝟘) δ₂ using (ref-eq; ref-and-l)

  module _ (L : Leaves) where

    pw-up : ∀ {s₀} → Pointwise s₀ → ∀ rest → noneg rest ≡ true → Up (memberᴾ s₀ rest) (env₃ x y z)
    pw-up {s₀} w rest nr = exs λ d → exs λ f → exs λ a → exs λ b → at d f a b
      where
        at : ∀ d f a b → Up (member-body s₀ rest) (env₃ x y z ,, d ,, f ,, a ,, b)
        at d f a b with x ≟ᵗ former′ s₀ d f
        ... | no nq = false (ref-and-l (ref-eq λ e → nq (lift-injective {u = x} {v = former′ s₀ d f} e)))
        ... | yes e =
          ands (same refl) (ands (same refl) (ands (same refl) (ands (same refl)
            (alls λ a′ → alls λ b′ → ors (leaf (L w e a′ b′)) (same nr)))))

    U : Up C₃ (env₃ x y z)
    U =
      ors (same refl) (ors (same refl) (ors (same refl)
        (ors (pw-up pi pointwise refl) (ors (pw-up isect everywhere refl)
          (ors (same refl) (ors (same refl) (same refl)))))))

    raise : ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ] ~ staged 𝟘 δ₁ K ∷ ~ staged (δ₁ ⊕ 𝟘) δ₂ K ∷ staged γ δ₂ K ∷ []
    raise = weaken (hgt-below C₃ (≤-< o u) u) ≤-refl (wk reorder (up {A = C₃} {ρ = env₃ x y z} U))

private
  type-raise :
    ∀ x y δ₁ δ₂ γ θ (o : δ₁ ⊕ 𝟙 ≤ δ₂) (l : δ₂ ≤ γ) (u : δ₂ < θ) → Typed.Leaves x y δ₁ δ₂ γ θ o l u
    → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ]
        ~ staged 𝟘 δ₁ (clause type (lift x ∷ lift y ∷ [])) ∷ ~ staged (δ₁ ⊕ 𝟙) δ₂ (clause type (lift x ∷ lift y ∷ []))
        ∷ staged γ δ₂ (clause type (lift x ∷ lift y ∷ [])) ∷ []
  type-raise x y δ₁ δ₂ γ θ o l u L =
    subst (λ K → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ] ~ staged 𝟘 δ₁ K ∷ ~ staged (δ₁ ⊕ 𝟙) δ₂ K ∷ staged γ δ₂ K ∷ [])
      (sym (clause₂ x y)) (Typed.raise x y δ₁ δ₂ γ θ o l u L)

  member-raise :
    ∀ x y z δ₁ δ₂ γ θ (o : δ₁ ⊕ 𝟘 ≤ δ₂) (l : δ₂ ≤ γ) (u : δ₂ < θ) → Membered.Leaves x y z δ₁ δ₂ γ θ o l u
    → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ]
        ~ staged 𝟘 δ₁ (clause member (lift x ∷ lift y ∷ lift z ∷ []))
        ∷ ~ staged (δ₁ ⊕ 𝟘) δ₂ (clause member (lift x ∷ lift y ∷ lift z ∷ []))
        ∷ staged γ δ₂ (clause member (lift x ∷ lift y ∷ lift z ∷ [])) ∷ []
  member-raise x y z δ₁ δ₂ γ θ o l u L =
    subst (λ K → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ] ~ staged 𝟘 δ₁ K ∷ ~ staged (δ₁ ⊕ 𝟘) δ₂ K ∷ staged γ δ₂ K ∷ [])
      (sym (clause₃ x y z)) (Membered.raise x y z δ₁ δ₂ γ θ o l u L)

  type-leaves :
    ∀ {s} → Binder s → ∀ d f d′ f′ → Base d → ∀ δ₁ δ₂ γ θ o l u
    → Typed.Leaves (former′ s d f) (former′ s d′ f′) δ₁ δ₂ γ θ o l u
  type-leaves b d f d′ f′ bd δ₁ δ₂ γ θ o l u b₀ e e′ a c =
    subst (λ d₀ → Leaf ω^⟨ θ ⟩ (δ₁ ⊕ 𝟙) γ _ d₀ a c) (proj₂ (former-injective e))
      (base-leaf bd (λ nz → ⊥-elim (nz (≤-< 𝟘≤ (<⊕𝟙 δ₁)))) a c)

  member-leaves :
    ∀ {s} → Pointwise s → ∀ d f y z → Base d → ∀ δ₁ δ₂ γ θ o l u
    → Membered.Leaves (former′ s d f) y z δ₁ δ₂ γ θ o l u
  member-leaves {s} w d f y z bd δ₁ δ₂ γ θ o l u w₀ e a c =
    subst (λ d₀ → Leaf ω^⟨ θ ⟩ (δ₁ ⊕ 𝟘) γ _ d₀ a c) (proj₂ (former-injective e)) (base-leaf bd back a c)
    where
      back : ¬ 𝟘 < δ₁ ⊕ 𝟘 → ⊢[ ω , ω^⟨ θ ⟩ ] Membered.Γ₀ (former′ s d f) y z δ₁ δ₂ γ θ o l u
      back nz =
        weaken (<⇒≤ (fin<ω (depth C₃))) ≤-refl
          (F.refute 𝟘 δ₁ {A = C₃} {ρ = env₃ (former′ s d f) y z} (zero-ref s d f y z (≤-trans (≤⊕ δ₁ 𝟘) (not<-≤ nz))))

  type-at : RaisingHard → ∀ x y → RaisingAt type (lift x ∷ lift y ∷ [])
  type-at hard x y δ₁ δ₂ γ θ o l u with formed? x | formed? y
  ... | unformed nx | _ = type-raise x y δ₁ δ₂ γ θ o l u λ _ e _ _ _ → ⊥-elim (nx e)
  ... | formed s d f | unformed ny = type-raise _ y δ₁ δ₂ γ θ o l u λ _ _ e′ _ _ → ⊥-elim (ny e′)
  ... | formed s d f | formed s′ d′ f′ with binder? s | s ≟ˢ s′
  ...   | no nb | _ =
    type-raise _ _ δ₁ δ₂ γ θ o l u λ b₀ e _ _ _ → ⊥-elim (nb (subst Binder (sym (proj₁ (former-injective e))) b₀))
  ...   | yes _ | no nq =
    type-raise _ _ δ₁ δ₂ γ θ o l u λ _ e e′ _ _ →
      ⊥-elim (nq (trans (proj₁ (former-injective e)) (sym (proj₁ (former-injective e′)))))
  ...   | yes b | yes refl with base? d
  ...     | yes bd = type-raise _ _ δ₁ δ₂ γ θ o l u (type-leaves b d f d′ f′ bd δ₁ δ₂ γ θ o l u)
  ...     | no nb = hard type _ (type-hard b d f d′ f′ nb) δ₁ δ₂ γ θ o l u

  member-at : RaisingHard → ∀ x y z → RaisingAt member (lift x ∷ lift y ∷ lift z ∷ [])
  member-at hard x y z δ₁ δ₂ γ θ o l u with formed? x
  ... | unformed nx = member-raise x y z δ₁ δ₂ γ θ o l u λ _ e _ _ → ⊥-elim (nx e)
  ... | formed s d f with pointwise? s
  ...   | no np =
    member-raise _ y z δ₁ δ₂ γ θ o l u λ w e _ _ → ⊥-elim (np (subst Pointwise (sym (proj₁ (former-injective e))) w))
  ...   | yes w with base? d
  ...     | yes bd = member-raise _ y z δ₁ δ₂ γ θ o l u (member-leaves w d f y z bd δ₁ δ₂ γ θ o l u)
  ...     | no nb = hard member _ (member-hard w d f y z nb) δ₁ δ₂ γ θ o l u

-- The raising hypothesis, from that for the clauses left.
raising : RaisingHard → Raising
raising hard type [] _ _ _ _ _ _ _ _ = same′ (here refl)
raising hard type (_ ∷ []) _ _ _ _ _ _ _ _ = same′ (here refl)
raising hard type (u ∷ v ∷ []) _ =
  subst (RaisingAt type) (cong₂ (λ a b → a ∷ b ∷ []) (lift-unlift u) (lift-unlift v)) (type-at hard (unlift u) (unlift v))
raising hard type (_ ∷ _ ∷ _ ∷ _) _ _ _ _ _ _ _ _ = same′ (here refl)
raising hard member [] _ _ _ _ _ _ _ _ = same′ (here refl)
raising hard member (_ ∷ []) _ _ _ _ _ _ _ _ = same′ (here refl)
raising hard member (_ ∷ _ ∷ []) _ _ _ _ _ _ _ _ = same′ (here refl)
raising hard member (u ∷ v ∷ w ∷ []) _ =
  subst (RaisingAt member)
    (cong₂ _∷_ (lift-unlift u) (cong₂ (λ a b → a ∷ b ∷ []) (lift-unlift v) (lift-unlift w)))
    (member-at hard (unlift u) (unlift v) (unlift w))
raising hard member (_ ∷ _ ∷ _ ∷ _ ∷ _) _ _ _ _ _ _ _ _ = same′ (here refl)
