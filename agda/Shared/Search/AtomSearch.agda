{-# OPTIONS --safe #-}

module Shared.Search.AtomSearch where

open import Agda.Builtin.String.Properties using (primStringFromListInjective)
open import Data.Char using (Char)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map; concatMap; length; deduplicate)
open import Data.List.Membership.Propositional using (_∈_; _∉_; lose)
open import Data.List.Membership.Propositional.Properties
  using (∈-map⁻; ∈-++⁻; ∈-concatMap⁻; ∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-concatMap⁺; ∈-deduplicate⁺)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; 1+n≰n; ≤-trans; m≤m⊔n; m≤n⊔m)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.String using (String; fromList)
open import Data.String.Properties using (_≟_)
open import Data.List.Membership.DecPropositional _≟_ using (_∈?_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (_∘_; id)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (from-yes)

open import Shared.Search.AtomRenaming as AtomRenaming
open import Shared.Evaluation.Decision as Decision using (evaluates?)
open import Shared.Evaluation.Depth using (depth; numeric-run)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; raise)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil; CApp; CQuote; numeral)

Stock : Set
Stock = List String

Injective : ∀ {A : Set} → (A → String) → Set
Injective f = ∀ {x y} → f x ≡ f y → x ≡ y

-- Try A, AA, ... . Each failed attempt removes one occurrence.
private
  remove : ∀ {x} {Γ : Stock} → x ∈ Γ →
    ∃ λ Δ → suc (length Δ) ≡ length Γ × (∀ {y} → y ∈ Γ → y ≢ x → y ∈ Δ)
  remove {Γ = _ ∷ xs} (here refl) =
    xs , refl , λ { (here e) ne → ⊥-elim (ne e) ; (there p) _ → p }
  remove {Γ = a ∷ xs} (there p) with remove p
  ... | ys , size , keep = a ∷ ys , cong suc size ,
    λ { (here e) _ → here e ; (there q) ne → there (keep q ne) }

  choose : ∀ n (Γ : Stock) → length Γ ≡ n → ∀ (s : List Char) →
    ∃ λ t → length s ≤ length t × fromList t ∉ Γ
  choose zero [] _ s = s , ≤-refl , λ ()
  choose (suc n) Γ size s with fromList s ∈? Γ
  ... | no outside = s , ≤-refl , outside
  ... | yes p with remove p
  ... | Δ , shorter , keep with choose n Δ (cong Data.Nat.pred (trans shorter size)) ('A' ∷ s)
  ... | t , longer , outside = t , ≤-trans (m≤n⇒m≤1+n ≤-refl) longer ,
    λ q → outside (keep q λ eq → 1+n≰n
      (subst (suc (length s) ≤_) (cong length (primStringFromListInjective t s eq)) longer))

spare : ∀ Γ → ∃ λ a → a ∉ Γ
spare Γ with choose (length Γ) Γ refl ('A' ∷ [])
... | s , _ , outside = fromList s , outside

private
  swap : String → String → String → String
  swap a b x with x ≟ a | x ≟ b
  ... | yes _ | _ = b
  ... | no  _ | yes _ = a
  ... | no  _ | no  _ = x

  swap-left : ∀ a b → swap a b a ≡ b
  swap-left a b with a ≟ a | a ≟ b
  ... | yes _ | _ = refl
  ... | no ne | _ = ⊥-elim (ne refl)

  swap-right : ∀ a b → swap a b b ≡ a
  swap-right a b with b ≟ a | b ≟ b
  ... | yes e | _ = e
  ... | no _ | yes _ = refl
  ... | no _ | no ne = ⊥-elim (ne refl)

  swap-stays : ∀ a b x → x ≢ a → x ≢ b → swap a b x ≡ x
  swap-stays a b x xa xb with x ≟ a | x ≟ b
  ... | yes e | _ = ⊥-elim (xa e)
  ... | no _ | yes e = ⊥-elim (xb e)
  ... | no _ | no _ = refl

  twice : ∀ a b x → swap a b (swap a b x) ≡ x
  twice a b x with x ≟ a | x ≟ b
  ... | yes refl | _ = swap-right a b
  ... | no _ | yes refl = swap-left a b
  ... | no xa | no xb = swap-stays a b x xa xb

  swap-inj : ∀ a b → Injective (swap a b)
  swap-inj a b {x} {y} e = trans (sym (twice a b x)) (trans (cong (swap a b) e) (twice a b y))

fresh : Stock → String
fresh Γ = proj₁ (spare Γ)

-- Traverse the bundle left to right. Only one choice can extend the stock.
data Order (Γ : Stock) : Tree → Stock → Set where
  known : ∀ {a} → a ∈ Γ → Order Γ (atom a) Γ
  new : Order Γ (atom (fresh Γ)) (fresh Γ ∷ Γ)
  fork : ∀ {x y Δ Θ} → Order Γ x Δ → Order Δ y Θ → Order Γ (x ∙ y) Θ

private
  variable
    Γ Δ Θ : Stock
    x y : Tree

  Extends : Stock → (String → String) → (String → String) → Set
  Extends Γ σ ρ = ∀ a → σ a ∈ Γ → ρ a ≡ σ a

  left : ∀ {a b c d : Tree} → a ∙ b ≡ c ∙ d → a ≡ c
  left refl = refl

  right : ∀ {a b c d : Tree} → a ∙ b ≡ c ∙ d → b ≡ d
  right refl = refl

  atom-eq : ∀ {a b} → Tree.atom a ≡ Tree.atom b → a ≡ b
  atom-eq refl = refl

Fixes : Stock → (String → String) → Set
Fixes Γ = Extends Γ id

-- Two representatives related by a renaming agree, including their final stocks.
rigid : ∀ {ρ} → Injective ρ → Fixes Γ ρ →
  Order Γ x Δ → Order Γ y Θ → mapAtoms ρ x ≡ y → x ≡ y × Δ ≡ Θ × Fixes Δ ρ
rigid inj fix (known p) (known q) e =
  trans (sym (cong atom (fix _ p))) e , refl , fix
rigid {Γ = Γ} inj fix (known p) new e =
  ⊥-elim (proj₂ (spare Γ) (subst (_∈ Γ) (trans (sym (fix _ p)) (atom-eq e)) p))
rigid {Γ = Γ} inj fix new (known q) e =
  ⊥-elim (proj₂ (spare Γ) (subst (_∈ Γ) (inj (trans (fix _ q) (sym (atom-eq e)))) q))
rigid inj fix new new e =
  refl , refl , λ { _ (here refl) → atom-eq e ; a (there p) → fix a p }
rigid inj fix (fork l r) (fork l′ r′) e with rigid inj fix l l′ (left e)
... | refl , refl , more with rigid inj more r r′ (right e)
... | refl , refl , done = refl , refl , done

private
  record Visit (Γ : Stock) (σ : String → String) (t : Tree) : Set where
    constructor visit
    field
      ρ′ : String → String
      Δ′ : Stock
      inject : Injective ρ′
      agree : Extends Γ σ ρ′
      keep : ∀ {a} → a ∈ Γ → a ∈ Δ′
      stable : ∀ τ → Extends Δ′ ρ′ τ → mapAtoms τ t ≡ mapAtoms ρ′ t
      order : Order Γ (mapAtoms ρ′ t) Δ′

  walk : ∀ Γ σ → Injective σ → ∀ t → Visit Γ σ t
  walk Γ σ inj (atom a) with σ a ∈? Γ
  ... | yes inΓ = visit σ Γ inj (λ _ _ → refl) id (λ τ e → cong atom (e a inΓ)) (known inΓ)
  ... | no out = visit ρ (b ∷ Γ) (inj ∘ swap-inj (σ a) b) agrees there
      (λ τ e → cong atom (e a (here moved))) (subst (λ z → Order Γ (atom z) (b ∷ Γ)) (sym moved) new)
    where
      b = fresh Γ
      ρ = swap (σ a) b ∘ σ
      moved : ρ a ≡ b
      moved = swap-left (σ a) b
      agrees : Extends Γ σ ρ
      agrees y p = swap-stays (σ a) b (σ y)
        (λ e → out (subst (_∈ Γ) e p)) (λ e → proj₂ (spare Γ) (subst (_∈ Γ) e p))
  walk Γ σ inj (x ∙ y) with walk Γ σ inj x
  ... | visit ρ Δ i₁ e₁ k₁ s₁ o₁ with walk Δ ρ i₁ y
  ... | visit τ Θ i₂ e₂ k₂ s₂ o₂ = visit τ Θ i₂ agree (k₂ ∘ k₁) stable
    (fork (subst (λ t → Order Γ t Δ) (sym (s₁ τ e₂)) o₁) o₂)
    where
      agree : Extends Γ σ τ
      agree a p = trans (e₂ a (subst (_∈ Δ) (sym (e₁ a p)) (k₁ p))) (e₁ a p)
      stable : ∀ υ → Extends Θ τ υ → mapAtoms υ (x ∙ y) ≡ mapAtoms τ (x ∙ y)
      stable υ e = cong₂ _∙_ (trans (s₁ υ both) (sym (s₁ τ e₂))) (s₂ υ e)
        where
          both : Extends Δ ρ υ
          both a p = trans (e a (subst (_∈ Θ) (sym (e₂ a p)) (k₂ p))) (e₂ a p)

canonical : ∀ Γ t → ∃ λ ρ → Injective ρ × Fixes Γ ρ × (∃ λ Δ → Order Γ (mapAtoms ρ t) Δ)
canonical Γ t with walk Γ id id t
... | visit ρ Δ inj fix _ _ o = ρ , inj , fix , Δ , o

Branch : Set
Branch = Tree × Stock

leaves : Stock → List Branch
leaves Γ = (atom (fresh Γ) , fresh Γ ∷ Γ) ∷ map (λ a → atom a , Γ) Γ

extend : Tree → Branch → Branch
extend x (y , Δ) = x ∙ y , Δ

trees : ℕ → Stock → List Branch
trees zero Γ = leaves Γ
trees (suc n) Γ = leaves Γ ++
  concatMap (λ { (x , Δ) → map (extend x) (trees n Δ) }) (trees n Γ)

height : Tree → ℕ
height (atom _) = zero
height (x ∙ y) = suc (height x ⊔ height y)

private
  pick : ∀ {P : Branch → Set} {xs} → Any P xs → ∃ λ b → b ∈ xs × P b
  pick {xs = b ∷ _} (here p) = b , here refl , p
  pick (there p) with pick p
  ... | b , member , result = b , there member , result

  from-leaves : (x , Δ) ∈ leaves Γ → Order Γ x Δ
  from-leaves (here refl) = new
  from-leaves {Γ = Γ} (there p) with ∈-map⁻ (λ a → atom a , Γ) p
  ... | a , belongs , refl = known belongs

ordered : ∀ n → (x , Δ) ∈ trees n Γ → Order Γ x Δ
ordered zero p = from-leaves p
ordered {Γ = Γ} (suc n) p with ∈-++⁻ (leaves Γ) p
... | inj₁ l = from-leaves l
... | inj₂ r with pick {xs = trees n Γ} (∈-concatMap⁻ (λ { (a , Ξ) → map (extend a) (trees n Ξ) }) r)
... | (a , Ξ) , l , parts with ∈-map⁻ (extend a) parts
... | (b , _) , q , refl = fork (ordered n l) (ordered n q)

private
  leaf : ∀ {n} → (x , Δ) ∈ leaves Γ → (x , Δ) ∈ trees n Γ
  leaf {n = zero} p = p
  leaf {n = suc _} p = ∈-++⁺ˡ p

  branches : ∀ {n} → (x , Δ) ∈ trees n Γ → (y , Θ) ∈ trees n Δ →
    (x ∙ y , Θ) ∈ trees (suc n) Γ
  branches {x = x} {Γ = Γ} {n = n} l r =
    ∈-++⁺ʳ (leaves Γ) (∈-concatMap⁺ f (lose {P = (_ ∈_) ∘ f} l (∈-map⁺ (extend x) r)))
    where
      f : Branch → List Branch
      f (z , Ξ) = map (extend z) (trees n Ξ)

  listed : ∀ {n} → Order Γ x Δ → height x ≤ n → (x , Δ) ∈ trees n Γ
  listed {n = n} (known p) _ = leaf {n = n} (there (∈-map⁺ (λ a → atom a , _) p))
  listed {n = n} new _ = leaf {n = n} (here refl)
  listed {n = suc n} (fork l r) (s≤s le) =
    branches {n = n} (listed l (≤-trans (m≤m⊔n _ _) le)) (listed r (≤-trans (m≤n⊔m _ _) le))

names : Tree → Stock
names (atom a) = a ∷ []
names (x ∙ y) = names x ++ names y

private
  fixes : ∀ {ρ} t → (∀ a → a ∈ names t → ρ a ≡ a) → mapAtoms ρ t ≡ t
  fixes (atom a) h = cong atom (h a (here refl))
  fixes (x ∙ y) h = cong₂ _∙_
    (fixes x (λ a p → h a (∈-++⁺ˡ p)))
    (fixes y (λ a p → h a (∈-++⁺ʳ (names x) p)))

  tags : Stock
  tags = "Nil" ∷ "Z" ∷ "S" ∷ "Clo" ∷ "Var" ∷ "Quote" ∷ "Pair" ∷
         "Lam" ∷ "App" ∷ "Let" ∷ "Split" ∷ "Eq" ∷ []

  for-tags : ∀ {ρ} → Injective ρ → Extends tags id ρ → Renaming ρ
  for-tags inj fix = record
    { injective = inj
    ; nil-tag   = fix _ (from-yes ("Nil" ∈? tags))
    ; zero-tag  = fix _ (from-yes ("Z" ∈? tags))
    ; succ-tag  = fix _ (from-yes ("S" ∈? tags))
    ; clo-tag   = fix _ (from-yes ("Clo" ∈? tags))
    ; var-tag   = fix _ (from-yes ("Var" ∈? tags))
    ; quote-tag = fix _ (from-yes ("Quote" ∈? tags))
    ; pair-tag  = fix _ (from-yes ("Pair" ∈? tags))
    ; lam-tag   = fix _ (from-yes ("Lam" ∈? tags))
    ; app-tag   = fix _ (from-yes ("App" ∈? tags))
    ; let-tag   = fix _ (from-yes ("Let" ∈? tags))
    ; split-tag = fix _ (from-yes ("Split" ∈? tags))
    ; eq-tag    = fix _ (from-yes ("Eq" ∈? tags))
    }

module Search (checker verdict : Tree) where
  support basis : Stock
  support = tags ++ (names checker ++ names verdict)
  basis = deduplicate _≟_ support

  include : ∀ {a} → a ∈ support → a ∈ basis
  include = ∈-deduplicate⁺ _≟_

  Runs : Tree → Tree → Set
  Runs k t = Evalᵣ k Nil (CApp (CQuote checker) (CQuote t)) verdict

  representative : ∀ {k t} → Runs k t →
    ∃ λ ρ → Injective ρ × Fixes basis ρ ×
      (∃ λ Δ → Order basis (mapAtoms ρ t) Δ × Runs k (mapAtoms ρ t))
  representative {t = t} p with canonical basis t
  ... | ρ , inj , fix , Δ , o = ρ , inj , fix , Δ , o ,
    Rename.same-verdict (for-tags inj (λ a q → fix a (include (∈-++⁺ˡ q))))
      (fixes checker (λ a q → fix a (include (∈-++⁺ʳ tags (∈-++⁺ˡ q)))))
      (fixes verdict (λ a q → fix a (include (∈-++⁺ʳ tags (∈-++⁺ʳ (names checker) q))))) p

  Hit : ℕ → Set
  Hit n = Any (λ b → Runs (numeral n) (proj₁ b)) (trees n basis)

  round? : ∀ n → Dec (Hit n)
  round? n = any? (λ b → evaluates? (numeral n) Nil
    (CApp (CQuote checker) (CQuote (proj₁ b))) verdict) (trees n basis)

  complete : ∀ {k t} → Runs k t → ∃ Hit
  complete {k} {t} p with representative p
  ... | ρ , _ , _ , Δ , order , q = n , lose {P = Runs (numeral n) ∘ proj₁}
      (listed order (m≤m⊔n (height u) (depth k)))
      (raise (m≤n⊔m (height u) (depth k)) (numeric-run q))
    where
      u = mapAtoms ρ t
      n = height u ⊔ depth k

  genuine : ∀ {n} → Hit n → ∃ λ t → (∃ λ Δ → Order basis t Δ) × Runs (numeral n) t
  genuine {n} hit with pick hit
  ... | (t , Δ) , member , p = t , (Δ , ordered n member) , p
