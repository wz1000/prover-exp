{-# OPTIONS --safe #-}

open import Shared.ProofTheory.Closing as Closing using (Trees)

-- The calculus with stages for the type predicates of level 0, with a
-- tree put for each name.
--
-- An atom other than one of SameType 0 with two arguments or SameMember 0
-- with three is decided as in `LevelEmbedding`: evaluation by evaluating,
-- a type predicate of another level as false, the rest left open. Of the
-- atoms of level 0 only those of members of Nat are decided, by whether
-- the two are the same numeral, at every stage: a numeral is a member of
-- Nat whatever the stage at which Nat is found a type. The others are
-- complex, and their clause is that of the kernel, at the trees the
-- arguments are.
module Base.Levels.LevelKernel (η : Trees) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using () renaming (suc to 1+)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Shared.ProofTheory.Closing as Closing
open import Base.Levels.LevelEmbedding as LevelEmbedding using (by-outside; clauses₂; clauses₃; Z₂; Z₃)
open import Base.Levels.LevelFormulas as LevelFormulas using (Atom; base; stage; Kind; type; member; staged; ~_)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; _≤_)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; _⊕_; ω^⟨_⟩)
import Shared.ProofTheory.Tait as T
open T using (Term; Sub; substᶠ; sub; _▸; ⇑; wk; lift; Atoms)
import Shared.Kernel.Syntax as S

-- Nat, and two trees that are the same numeral.

data IsNat : Term 0 → Set where
  nat : IsNat (T.atom "Nat")

is-nat? : (t : Term 0) → Dec (IsNat t)
is-nat? (T.atom s) with s ≟ˢ "Nat"
... | yes refl = yes nat
... | no d = no λ { nat → d refl }
is-nat? (_ T.∙ _) = no λ ()

data Numeral : Term 0 → Term 0 → Set where
  zero : Numeral (T.atom "Z") (T.atom "Z")
  succ : ∀ {a b} → Numeral a b → Numeral (T.atom "S" T.∙ a) (T.atom "S" T.∙ b)

numeral? : ∀ a b → Dec (Numeral a b)
numeral? (T.atom s) (T.atom s′) with s ≟ˢ "Z" | s′ ≟ˢ "Z"
... | yes refl | yes refl = yes zero
... | no d | _ = no λ { zero → d refl }
... | _ | no d = no λ { zero → d refl }
numeral? (T.atom s) (_ T.∙ _) = no λ ()
numeral? (_ T.∙ _) (T.atom s) = no λ ()
numeral? (T.atom s T.∙ a) (T.atom s′ T.∙ b) with s ≟ˢ "S" | s′ ≟ˢ "S" | numeral? a b
... | yes refl | yes refl | yes n = yes (succ n)
... | yes refl | yes refl | no d = no λ { (succ n) → d n }
... | no d | _ | _ = no λ { (succ _) → d refl }
... | yes refl | no d | _ = no λ { (succ _) → d refl }
numeral? (T.atom s T.∙ a) ((_ T.∙ _) T.∙ b) = no λ ()
numeral? ((_ T.∙ _) T.∙ a) (_ T.∙ b) = no λ ()

-- The atoms decided.

Fact Fiction : Atom → List (Term 0) → Set
Fact (base p) ts = T.Fact by-outside p ts
Fact (stage type _) _ = ⊥
Fact (stage member _) (t ∷ a ∷ b ∷ []) = IsNat t × Numeral a b
Fact (stage member _) _ = ⊥
Fiction (base p) ts = T.Fiction by-outside p ts
Fiction (stage type _) _ = ⊥
Fiction (stage member _) (t ∷ a ∷ b ∷ []) = IsNat t × ¬ Numeral a b
Fiction (stage member _) _ = ⊥

never-both : ∀ {x ts} → Fact x ts → Fiction x ts → ⊥
never-both {base p} {ts} f g = T.never-both by-outside {p} {ts} f g
never-both {stage member _} {t ∷ a ∷ b ∷ []} (_ , n) (_ , m) = m n

-- The atoms not decided.

Complex : Kind → List (Term 0) → Set
Complex type _ = ⊤
Complex member (t ∷ a ∷ b ∷ []) = ¬ IsNat t
Complex member _ = ⊤

complex? : ∀ k ts → Dec (Complex k ts)
complex? type _ = yes tt
complex? member (t ∷ a ∷ b ∷ []) with is-nat? t
... | yes i = no λ c → c i
... | no d = yes d
complex? member [] = yes tt
complex? member (_ ∷ []) = yes tt
complex? member (_ ∷ _ ∷ []) = yes tt
complex? member (_ ∷ _ ∷ _ ∷ _ ∷ _) = yes tt

not-fact : ∀ {k γ ts} → Complex k ts → Fact (stage k γ) ts → ⊥
not-fact {member} {ts = t ∷ a ∷ b ∷ []} c (i , _) = c i

not-fiction : ∀ {k γ ts} → Complex k ts → Fiction (stage k γ) ts → ⊥
not-fiction {member} {ts = t ∷ a ∷ b ∷ []} c (i , _) = c i

fact-or-fiction : ∀ {k γ ts} → ¬ Complex k ts → Fact (stage k γ) ts ⊎ Fiction (stage k γ) ts
fact-or-fiction {type} n = ⊥-elim (n tt)
fact-or-fiction {member} {ts = t ∷ a ∷ b ∷ []} n with is-nat? t
... | no d = ⊥-elim (n d)
... | yes i with numeral? a b
...   | yes m = inj₁ (i , m)
...   | no d = inj₂ (i , d)
fact-or-fiction {member} {ts = []} n = ⊥-elim (n tt)
fact-or-fiction {member} {ts = _ ∷ []} n = ⊥-elim (n tt)
fact-or-fiction {member} {ts = _ ∷ _ ∷ []} n = ⊥-elim (n tt)
fact-or-fiction {member} {ts = _ ∷ _ ∷ _ ∷ _ ∷ _} n = ⊥-elim (n tt)

fact-stable : ∀ {k γ γ′ ts} → Fact (stage k γ) ts → Fact (stage k γ′) ts
fact-stable {member} {ts = t ∷ a ∷ b ∷ []} f = f

fiction-stable : ∀ {k γ γ′ ts} → Fiction (stage k γ) ts → Fiction (stage k γ′) ts
fiction-stable {member} {ts = t ∷ a ∷ b ∷ []} f = f

-- The clauses of the kernel at the arguments.

Clauses₂ : T.Form 2
Clauses₂ = form (↑ (↑ ⟪ η ⟫)) clauses₂

Clauses₃ : T.Form 3
Clauses₃ = form (↑ (↑ (↑ ⟪ η ⟫))) clauses₃

two : Term 0 → Term 0 → Sub 2 0
two u v zero = v
two u v (suc zero) = u

three : Term 0 → Term 0 → Term 0 → Sub 3 0
three u v w zero = w
three u v w (suc zero) = v
three u v w (suc (suc zero)) = u

clause : Kind → List (Term 0) → T.Form 0
clause type (u ∷ v ∷ []) = substᶠ (two u v) Clauses₂
clause member (u ∷ v ∷ w ∷ []) = substᶠ (three u v w) Clauses₃
clause _ _ = T.ne nil nil

-- The clauses an instance of a closure axiom reads.

private
  wk-wk-lift : ∀ {m} (u : S.Tree) → wk {1+ m} (wk {m} (lift u)) ≡ lift u
  wk-wk-lift u = trans (cong wk (wk-lift u)) (wk-lift u)

  wk³-lift : ∀ {m} (u : S.Tree) → wk {1+ (1+ m)} (wk {1+ m} (wk {m} (lift u))) ≡ lift u
  wk³-lift u = trans (cong wk (wk-wk-lift u)) (wk-lift u)

clause-type :
  ∀ s t → Z₂ s t Clauses₂ ≡ clause type (sub (t ▸) (wk (lift s)) ∷ lift t ∷ [])
clause-type s t =
  trans (cong (substᶠ (t ▸)) (substᶠ-form (⇑ (s ▸)) (↑ (↑ ⟪ η ⟫)) clauses₂))
    (trans (substᶠ-form (t ▸) (λ x → sub (⇑ (s ▸)) (↑ (↑ ⟪ η ⟫) x)) clauses₂)
      (trans (form-cong alike clauses₂)
        (sym (substᶠ-form (two (sub (t ▸) (wk (lift s))) (lift t)) (↑ (↑ ⟪ η ⟫)) clauses₂))))
  where
    alike :
      ∀ x → sub (t ▸) (sub (⇑ (s ▸)) (↑ (↑ ⟪ η ⟫) x))
        ≡ sub (two (sub (t ▸) (wk (lift s))) (lift t)) (↑ (↑ ⟪ η ⟫) x)
    alike (S.bound zero) = refl
    alike (S.bound (suc zero)) = refl
    alike (S.free y) =
      trans (ground (ground (wk-wk-lift (η y)) (⇑ (s ▸))) (t ▸))
        (sym (ground (wk-wk-lift (η y)) (two (sub (t ▸) (wk (lift s))) (lift t))))

clause-member :
  ∀ s t u → Z₃ s t u Clauses₃
    ≡ clause member (sub (u ▸) (sub (⇑ (t ▸)) (wk (wk (lift s)))) ∷ sub (u ▸) (wk (lift t)) ∷ lift u ∷ [])
clause-member s t u =
  trans (cong (λ A → substᶠ (u ▸) (substᶠ (⇑ (t ▸)) A)) (substᶠ-form (⇑ (⇑ (s ▸))) (↑ (↑ (↑ ⟪ η ⟫))) clauses₃))
    (trans (cong (substᶠ (u ▸)) (substᶠ-form (⇑ (t ▸)) (λ x → sub (⇑ (⇑ (s ▸))) (↑ (↑ (↑ ⟪ η ⟫)) x)) clauses₃))
      (trans (substᶠ-form (u ▸) (λ x → sub (⇑ (t ▸)) (sub (⇑ (⇑ (s ▸))) (↑ (↑ (↑ ⟪ η ⟫)) x))) clauses₃)
        (trans (form-cong alike clauses₃) (sym (substᶠ-form (three a b c) (↑ (↑ (↑ ⟪ η ⟫))) clauses₃)))))
  where
    a = sub (u ▸) (sub (⇑ (t ▸)) (wk (wk (lift s))))
    b = sub (u ▸) (wk (lift t))
    c = lift u

    alike :
      ∀ x → sub (u ▸) (sub (⇑ (t ▸)) (sub (⇑ (⇑ (s ▸))) (↑ (↑ (↑ ⟪ η ⟫)) x)))
        ≡ sub (three a b c) (↑ (↑ (↑ ⟪ η ⟫)) x)
    alike (S.bound zero) = refl
    alike (S.bound (suc zero)) = refl
    alike (S.bound (suc (suc zero))) = refl
    alike (S.free y) =
      trans (ground (ground (ground (wk³-lift (η y)) (⇑ (⇑ (s ▸)))) (⇑ (t ▸))) (u ▸))
        (sym (ground (wk³-lift (η y)) (three a b c)))

open import Base.Levels.LevelLemmas
  Fact Fiction never-both Complex complex? not-fact not-fiction clause fact-or-fiction fact-stable fiction-stable
  public

-- What a complex atom unfolds to at two stages, read at a third with what
-- it assumes at any stage above: what it assumes of the members of a type
-- found at δ₁ is assumed at δ₁ + 1 and holds there, whatever stage they
-- were found members at. This is what reading a clause twice is for; it
-- holds in the model of the stages because a member of a type at any stage
-- is one at the stage after the type's, which is proved from the types
-- being partial equivalence relations at each stage, as in `Types`.
Raising : Set
Raising =
  ∀ k ts → Complex k ts → ∀ δ₁ δ₂ γ θ → δ₁ ⊕ gap k ≤ δ₂ → δ₂ ≤ γ → δ₂ < θ
  → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ]
      ~ staged 𝟘 δ₁ (clause k ts) ∷ ~ staged (δ₁ ⊕ gap k) δ₂ (clause k ts) ∷ staged γ δ₂ (clause k ts) ∷ []
