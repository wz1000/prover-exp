{-# OPTIONS --safe #-}

-- The terms of theories/Shared/Ordinals/phi.px over an order of indices, read as ordinals.
--
-- phiBelow, unfixed and phiIn are transcribed in the way of DenoteLists,
-- over the membership test m and the comparison l of the indices. A
-- Reading of an order (m, l) reads its members one to one as ordinals
-- below Γ₀ in normal form (Veblen), so that l is the order of what they
-- are read as. A term, a list of principal terms a :: x, is read as the
-- sum of the φ(a, x): that is a reading of the order of the terms,
-- phiTerms and phiTermOrder (`terms`). If the members are read as exactly
-- the ordinals below c, the terms are read as exactly those below φ(c, 0)
-- (`exactly`).
module Shared.Denotation.DenoteVeblen where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Nil)
open import Shared.Ordinals.Veblen as Veblen
  using ( T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; zero<; head<; tail<; ⟨_,_⟩≺⟨_,_⟩; arg<; arg≡; fst<; snd<
        ; _≤ᵛ_; heads; <ᵛ-trans; ≺-trans; <φ-snd; <ᵛ-irrefl; <ᵛ-asym; 𝟎≤; lead
        ; Unfixed; zero; sum; low; Normal; φ⟨_,_⟩+_[_,_])
import Shared.Ordinals.Veblen as V

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} →
          a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

  equal-intro : ∀ {s t} → s ≡ t → (s == t) ≡ true
  equal-intro {s} refl = self s

  never : ∀ c → (if c then false else false) ≡ true → false ≡ true
  never true e = e
  never false e = e

-- The programs, over the indices given by m and l.

module Programs (m : Tree → Bool) (l : Tree → Tree → Bool) where

  -- def unfixed = fun l a x ->
  --   case x of
  --     { q :: rest ->
  --         (case rest of
  --           { [] -> (case q of { b :: z -> (if l a b then False else True) ; _ -> True })
  --           ; _ -> True
  --           })
  --     ; _ -> True
  --     }
  unfixedOne : Tree → Tree → Bool
  unfixedOne a (atom _) = true
  unfixedOne a (b ∙ z) = if l a b then false else true

  unfixed : Tree → Tree → Bool
  unfixed a (atom _) = true
  unfixed a (q ∙ rest) = if rest == Nil then unfixedOne a q else true

  -- lexBelow l [] y.
  nonEmpty : Tree → Bool
  nonEmpty (atom _) = false
  nonEmpty (_ ∙ _) = true

  -- def rec phiBelow = fun m l p q ->
  --   case p of
  --     { a :: x ->
  --         (case q of
  --           { b :: y ->
  --               (let order = Clo [phiBelow, m, l] (App (App (App (Var 1) (Var 2)) (Var 3)) (Var 0)) in
  --                if both (m a) (m b)
  --                  then
  --                    (if l a b
  --                      then lexBelow order x [q]
  --                      else
  --                        (if a == b
  --                          then lexBelow order x y
  --                          else (if l b a then lexBelow order [p] y else False)))
  --                  else False)
  --           ; _ -> False
  --           })
  --     ; _ -> False
  --     }
  --
  -- order is phiBelow m l. lexBelow order is written out below as lexPhi,
  -- and for the lists [q] and [p] as belowOne and oneBelow, so that the
  -- recursion is plainly structural; phiBelow-is states the program as
  -- written.
  mutual
    phiBelow : Tree → Tree → Bool
    phiBelow (atom _) q = false
    phiBelow (a ∙ x) (atom _) = false
    phiBelow (a ∙ x) (b ∙ y) =
      if both (m a) (m b)
        then
          (if l a b
            then belowOne x (b ∙ y)
            else
              (if a == b
                then lexPhi x y
                else (if l b a then oneBelow (a ∙ x) y else false)))
        else false

    lexPhi : Tree → Tree → Bool
    lexPhi a (atom _) = false
    lexPhi (atom _) (y ∙ ys) = true
    lexPhi (x ∙ xs) (y ∙ ys) = if phiBelow x y then true else (if x == y then lexPhi xs ys else false)

    belowOne : Tree → Tree → Bool
    belowOne (atom _) q = true
    belowOne (x ∙ xs) q = if phiBelow x q then true else (if x == q then false else false)

    oneBelow : Tree → Tree → Bool
    oneBelow p (atom _) = false
    oneBelow p (y ∙ ys) = if phiBelow p y then true else (if p == y then nonEmpty ys else false)

  -- def rec phiIn = fun m l p ->
  --   case p of
  --     { a :: x ->
  --         both (m a)
  --           (both
  --             (isDescending
  --               (Clo [phiIn, m, l] (App (App (App (Var 1) (Var 2)) (Var 3)) (Var 0)))
  --               (Clo [phiBelow, m, l] (App (App (App (Var 1) (Var 2)) (Var 3)) (Var 0)))
  --               x)
  --             (unfixed l a x))
  --     ; _ -> False
  --     }
  --
  -- isDescending (phiIn m l) (phiBelow m l) is written out as descending;
  -- phiIn-is states the program as written.
  mutual
    phiIn : Tree → Bool
    phiIn (atom _) = false
    phiIn (a ∙ x) = both (m a) (both (descending x) (unfixed a x))

    descending : Tree → Bool
    descending (atom s) = atom s == Nil
    descending (x ∙ xs) = both (phiIn x) (both (boundedBy phiBelow x xs) (descending xs))

  -- notation phiTerms(m, l) := listsOf(phiMember(m, l), phiOrd(m, l))
  phiTerms : Tree → Bool
  phiTerms = isDescending phiIn phiBelow

  -- notation phiTermOrder(m, l) := lexOf(phiOrd(m, l))
  phiTermOrder : Tree → Tree → Bool
  phiTermOrder = lexBelow phiBelow

  -- The functions written out are the programs.

  lexPhi-is : ∀ x y → lexPhi x y ≡ lexBelow phiBelow x y
  lexPhi-is x (atom _) = refl
  lexPhi-is (atom _) (y ∙ ys) = refl
  lexPhi-is (x ∙ xs) (y ∙ ys) =
    cong (λ r → if phiBelow x y then true else (if x == y then r else false)) (lexPhi-is xs ys)

  belowOne-is : ∀ x q → belowOne x q ≡ lexBelow phiBelow x (q ∙ Nil)
  belowOne-is (atom _) q = refl
  belowOne-is (x ∙ xs) q = refl

  oneBelow-is : ∀ p y → oneBelow p y ≡ lexBelow phiBelow (p ∙ Nil) y
  oneBelow-is p (atom _) = refl
  oneBelow-is p (y ∙ atom _) = refl
  oneBelow-is p (y ∙ (_ ∙ _)) = refl

  descending-is : ∀ x → descending x ≡ isDescending phiIn phiBelow x
  descending-is (atom _) = refl
  descending-is (x ∙ xs) =
    cong (λ r → both (phiIn x) (both (boundedBy phiBelow x xs) r)) (descending-is xs)

  phiBelow-is : ∀ a x b y →
    phiBelow (a ∙ x) (b ∙ y) ≡
      (if both (m a) (m b)
        then
          (if l a b
            then lexBelow phiBelow x ((b ∙ y) ∙ Nil)
            else
              (if a == b
                then lexBelow phiBelow x y
                else (if l b a then lexBelow phiBelow ((a ∙ x) ∙ Nil) y else false)))
        else false)
  phiBelow-is a x b y =
    cong₃ (λ u v w → if both (m a) (m b)
                       then (if l a b then u else (if a == b then v else (if l b a then w else false)))
                       else false)
          (belowOne-is x (b ∙ y)) (lexPhi-is x y) (oneBelow-is (a ∙ x) y)

  phiIn-is : ∀ a x → phiIn (a ∙ x) ≡ both (m a) (both (isDescending phiIn phiBelow x) (unfixed a x))
  phiIn-is a x = cong (λ r → both (m a) (both r (unfixed a x))) (descending-is x)

-- A reading of an order (m, l): its members read one to one as ordinals
-- in normal form, with l the order of what they are read as.

record Reading (m : Tree → Bool) (l : Tree → Tree → Bool) : Set where
  field
    read : Tree → T
    normal : ∀ {a} → m a ≡ true → Normal (read a)
    injective : ∀ {a b} → m a ≡ true → m b ≡ true → read a ≡ read b → a ≡ b
    keeps : ∀ {a b} → m a ≡ true → m b ≡ true → l a b ≡ true → read a <ᵛ read b
    reflects : ∀ {a b} → m a ≡ true → m b ≡ true → read a <ᵛ read b → l a b ≡ true

-- The members are read as exactly the ordinals below c.
record Exactly {m l} (r : Reading m l) (c : T) : Set where
  field
    bounded : ∀ {a} → m a ≡ true → Reading.read r a <ᵛ c
    onto : ∀ {y} → Normal y → y <ᵛ c → Σ Tree λ a → m a ≡ true × Reading.read r a ≡ y

-- About terms φ(a, b) + c.

private
  variable
    a b c d a′ b′ c′ : T

  φ-injective : φ⟨ a , b ⟩+ c ≡ φ⟨ a′ , b′ ⟩+ c′ → (a ≡ a′) × (b ≡ b′) × (c ≡ c′)
  φ-injective refl = refl , refl , refl

  split< : φ⟨ a , b ⟩+ c <ᵛ φ⟨ a′ , b′ ⟩+ d → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ ⊎ ((a ≡ a′) × (b ≡ b′) × c <ᵛ d)
  split< (head< p) = inj₁ p
  split< (tail< p) = inj₂ (refl , refl , p)

  snd≡ : a ≡ a′ → b <ᵛ b′ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩
  snd≡ refl p = snd< p

  -- Of φ(a, b) below φ(a′, b′), as the indices compare.
  fst-below : a <ᵛ a′ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → b <ᵛ φ⟨ a′ , b′ ⟩
  fst-below {b = b} {b′ = b′} _ (arg< p) = <ᵛ-trans (<φ-snd b) (<ᵛ-trans p (<φ-snd b′))
  fst-below {b = b} _ arg≡ = <ᵛ-trans (<φ-snd b) (<φ-snd _)
  fst-below _ (fst< _ q) = q
  fst-below {a = a} p (snd< _) = ⊥-elim (<ᵛ-irrefl a p)

  snd-below : ⟨ a , b ⟩≺⟨ a , b′ ⟩ → b <ᵛ b′
  snd-below {b = b} (arg< p) = <ᵛ-trans (<φ-snd b) p
  snd-below {b = b} arg≡ = <φ-snd b
  snd-below {a = a} (fst< p _) = ⊥-elim (<ᵛ-irrefl a p)
  snd-below (snd< p) = p

  arg-below : a′ <ᵛ a → Unfixed a′ b′ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → φ⟨ a , b ⟩ <ᵛ b′
  arg-below _ _ (arg< p) = p
  arg-below p u arg≡ = ⊥-elim (V.unfixed u p)
  arg-below p _ (fst< q _) = ⊥-elim (<ᵛ-asym p q)
  arg-below {a = a} p _ (snd< _) = ⊥-elim (<ᵛ-irrefl a p)

  below-φ0 : φ⟨ a , b ⟩+ c <ᵛ φ⟨ c′ , 𝟎 ⟩ → a <ᵛ c′ × b <ᵛ φ⟨ c′ , 𝟎 ⟩
  below-φ0 (head< (fst< p q)) = p , q
  below-φ0 (head< (arg< ()))
  below-φ0 (head< (snd< ()))
  below-φ0 (tail< ())

  rest-below : ∀ c → lead c ≤ᵛ φ⟨ a , b ⟩ → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → c <ᵛ φ⟨ a′ , b′ ⟩
  rest-below 𝟎 _ _ = zero<
  rest-below (φ⟨ _ , _ ⟩+ _) (inj₁ p) q = head< (≺-trans (heads p) q)
  rest-below (φ⟨ _ , _ ⟩+ _) (inj₂ refl) q = head< q

  only : ∀ {x} → x ≡ 𝟎 → Unfixed a (φ⟨ a′ , b′ ⟩+ x) → Unfixed a φ⟨ a′ , b′ ⟩
  only refl u = u

-- The reading of the terms.

module Terms {m l} (r : Reading m l) where
  open Programs m l
  open Reading r renaming
    (read to ι; normal to ι-normal; injective to ι-injective; keeps to ι-keeps; reflects to ι-reflects)

  -- A term is read as the sum of the φ(a, x) of its principal terms a :: x.
  ⟦_⟧ : Tree → T
  ⟦ (a ∙ x) ∙ rest ⟧ = φ⟨ ι a , ⟦ x ⟧ ⟩+ ⟦ rest ⟧
  ⟦ _ ⟧ = 𝟎

  -- What the programs accept, with the tree accepted.

  record Term (t : Tree) : Set where
    constructor term
    field accepted : descending t ≡ true

  record Principal (p : Tree) : Set where
    constructor principal
    field accepted : phiIn p ≡ true

  parts : ∀ {a x} → Principal (a ∙ x) → (m a ≡ true) × Term x × (unfixed a x ≡ true)
  parts {a} {x} (principal e) with both-true (m a) e
  ... | ma , e′ with both-true (descending x) e′
  ...   | dx , ux = ma , term dx , ux

  entries : ∀ {p rest} → Term (p ∙ rest) → Principal p × (boundedBy phiBelow p rest ≡ true) × Term rest
  entries {p} {rest} (term e) with both-true (phiIn p) e
  ... | pp , e′ with both-true (boundedBy phiBelow p rest) e′
  ...   | bp , dr = principal pp , bp , term dr

  private
    tail≡ : ∀ {a x b y c d} → a ∙ x ≡ b ∙ y → c <ᵛ d → φ⟨ ι a , ⟦ x ⟧ ⟩+ c <ᵛ φ⟨ ι b , ⟦ y ⟧ ⟩+ d
    tail≡ refl p = tail< p

    nonEmpty-sound : ∀ {t} → Term t → nonEmpty t ≡ true → 𝟎 <ᵛ ⟦ t ⟧
    nonEmpty-sound {atom _} _ ()
    nonEmpty-sound {atom _ ∙ _} (term ()) _
    nonEmpty-sound {(_ ∙ _) ∙ _} _ _ = zero<

    nonEmpty-complete : ∀ {t} → Term t → 𝟎 <ᵛ ⟦ t ⟧ → nonEmpty t ≡ true
    nonEmpty-complete {atom _} _ ()
    nonEmpty-complete {atom _ ∙ _} (term ()) _
    nonEmpty-complete {(_ ∙ _) ∙ _} _ _ = refl

  -- What the comparison says is so of what the terms are read as.

  sound : ∀ {a x b y} → Principal (a ∙ x) → Principal (b ∙ y) →
          phiBelow (a ∙ x) (b ∙ y) ≡ true → ⟨ ι a , ⟦ x ⟧ ⟩≺⟨ ι b , ⟦ y ⟧ ⟩
  sound-lex : ∀ {s t} → Term s → Term t → lexPhi s t ≡ true → ⟦ s ⟧ <ᵛ ⟦ t ⟧
  sound-belowOne : ∀ {s b y} → Term s → Principal (b ∙ y) →
                   belowOne s (b ∙ y) ≡ true → ⟦ s ⟧ <ᵛ φ⟨ ι b , ⟦ y ⟧ ⟩
  sound-oneBelow : ∀ {a x t} → Principal (a ∙ x) → Term t →
                   oneBelow (a ∙ x) t ≡ true → φ⟨ ι a , ⟦ x ⟧ ⟩ <ᵛ ⟦ t ⟧

  sound {a} {x} {b} {y} pa pb e with parts pa | parts pb
  ... | ma , dx , _ | mb , dy , _ with if-true (both-intro ma mb) e | decide (l a b)
  ...   | e₁ | inj₁ lab = fst< (ι-keeps ma mb lab) (sound-belowOne dx pb (if-true lab e₁))
  ...   | e₁ | inj₂ nlab with if-false nlab e₁ | decide (a == b)
  ...     | e₂ | inj₁ eab = snd≡ (cong ι (same eab)) (sound-lex dx dy (if-true eab e₂))
  ...     | e₂ | inj₂ neab with if-false neab e₂ | decide (l b a)
  ...       | e₃ | inj₁ lba = arg< (sound-oneBelow pa dy (if-true lba e₃))
  ...       | e₃ | inj₂ nlba with () ← if-false nlba e₃

  sound-lex {s} {atom _} _ _ ()
  sound-lex {atom _} {(b ∙ y) ∙ t} _ _ _ = zero<
  sound-lex {atom _} {atom _ ∙ t} _ (term ()) _
  sound-lex {atom _ ∙ s} {_ ∙ t} (term ()) _ _
  sound-lex {(a ∙ x) ∙ s} {atom _ ∙ t} _ (term ()) _
  sound-lex {(a ∙ x) ∙ s} {(b ∙ y) ∙ t} ds dt e
    with entries ds | entries dt | decide (phiBelow (a ∙ x) (b ∙ y))
  ... | pa , _ , _ | pb , _ , _ | inj₁ p = head< (sound pa pb p)
  ... | _ , _ , ds′ | _ , _ , dt′ | inj₂ p with decide ((a ∙ x) == (b ∙ y))
  ...   | inj₁ q = tail≡ (same q) (sound-lex ds′ dt′ (if-true q (if-false p e)))
  ...   | inj₂ q with () ← if-false q (if-false p e)

  sound-belowOne {atom _} _ _ _ = zero<
  sound-belowOne {atom _ ∙ s} (term ()) _ _
  sound-belowOne {(a ∙ x) ∙ s} {b} {y} ds pb e with entries ds | decide (phiBelow (a ∙ x) (b ∙ y))
  ... | pa , _ | inj₁ p = head< (sound pa pb p)
  ... | _ | inj₂ p with () ← never ((a ∙ x) == (b ∙ y)) (if-false p e)

  sound-oneBelow {t = atom _} _ _ ()
  sound-oneBelow {t = atom _ ∙ t} _ (term ()) _
  sound-oneBelow {a} {x} {(b ∙ y) ∙ t} pa dt e with entries dt | decide (phiBelow (a ∙ x) (b ∙ y))
  ... | pb , _ | inj₁ p = head< (sound pa pb p)
  ... | _ , _ , dt′ | inj₂ p with decide ((a ∙ x) == (b ∙ y))
  ...   | inj₁ q = tail≡ (same q) (nonEmpty-sound dt′ (if-true q (if-false p e)))
  ...   | inj₂ q with () ← if-false q (if-false p e)

  -- The terms are read as normal forms.

  unfixed-sound : ∀ {a x} → m a ≡ true → Term x → unfixed a x ≡ true → Unfixed (ι a) ⟦ x ⟧
  unfixed-sound {x = atom _} _ _ _ = zero
  unfixed-sound {x = atom _ ∙ _} _ (term ()) _
  unfixed-sound {a} {(b ∙ z) ∙ rest} ma dx ux with entries dx | decide (rest == Nil)
  ... | pb , _ , _ | inj₁ q = one (same q) (proj₁ (parts pb)) (if-true q ux)
    where
      one : rest ≡ Nil → m b ≡ true → unfixedOne a (b ∙ z) ≡ true → Unfixed (ι a) ⟦ (b ∙ z) ∙ rest ⟧
      one refl mb u with decide (l a b)
      ... | inj₁ lab with () ← if-true lab u
      ... | inj₂ nlab =
        low (V.not< (ι-normal ma) (ι-normal mb) λ p → true≢false (trans (sym (ι-reflects ma mb p)) nlab))
  ... | _ , _ , dr | inj₂ q = several dr q
    where
      several : ∀ {rest} → Term rest → (rest == Nil) ≡ false →
                Unfixed (ι a) (φ⟨ ι b , ⟦ z ⟧ ⟩+ ⟦ rest ⟧)
      several {atom _} (term d) q = ⊥-elim (true≢false (trans (sym d) q))
      several {atom _ ∙ _} (term ()) _
      several {(_ ∙ _) ∙ _} _ _ = sum

  bound-sound : ∀ {a x s} → Principal (a ∙ x) → Term s →
                boundedBy phiBelow (a ∙ x) s ≡ true → lead ⟦ s ⟧ ≤ᵛ φ⟨ ι a , ⟦ x ⟧ ⟩
  bound-sound {s = atom _} _ _ _ = 𝟎≤
  bound-sound {s = atom _ ∙ _} _ (term ()) _
  bound-sound {a} {x} {(b ∙ y) ∙ s} pa ds e with entries ds | decide ((b ∙ y) == (a ∙ x))
  ... | _ | inj₁ q = inj₂ (lead≡ (same q))
    where
      lead≡ : b ∙ y ≡ a ∙ x → φ⟨ ι b , ⟦ y ⟧ ⟩ ≡ φ⟨ ι a , ⟦ x ⟧ ⟩
      lead≡ refl = refl
  ... | pb , _ | inj₂ q = inj₁ (head< (sound pb pa (if-false q e)))

  normal : ∀ {t} → Term t → Normal ⟦ t ⟧
  normal {atom _} _ = V.𝟎
  normal {atom _ ∙ _} (term ())
  normal {(a ∙ x) ∙ s} d with entries d
  ... | pa , bs , ds with parts pa
  ...   | ma , dx , ux =
    φ⟨ ι-normal ma , normal dx ⟩+ normal ds [ unfixed-sound ma dx ux , bound-sound pa ds bs ]

  -- One to one.

  principal-injective : ∀ {a x b y} → Principal (a ∙ x) → Principal (b ∙ y) →
                        ι a ≡ ι b → ⟦ x ⟧ ≡ ⟦ y ⟧ → a ∙ x ≡ b ∙ y
  injective : ∀ {s t} → Term s → Term t → ⟦ s ⟧ ≡ ⟦ t ⟧ → s ≡ t

  principal-injective pa pb ea ex with parts pa | parts pb
  ... | ma , dx , _ | mb , dy , _ = cong₂ _∙_ (ι-injective ma mb ea) (injective dx dy ex)

  injective {atom s} {atom t} (term ds) (term dt) _ =
    trans (same {atom s} {Nil} ds) (sym (same {atom t} {Nil} dt))
  injective {atom _} {(b ∙ y) ∙ t} _ _ ()
  injective {(a ∙ x) ∙ s} {atom _} _ _ ()
  injective {atom _} {atom _ ∙ _} _ (term ()) _
  injective {atom _ ∙ _} (term ()) _ _
  injective {(a ∙ x) ∙ s} {atom _ ∙ _} _ (term ()) _
  injective {(a ∙ x) ∙ s} {(b ∙ y) ∙ t} ds dt e with entries ds | entries dt | φ-injective e
  ... | pa , _ , ds′ | pb , _ , dt′ | ea , ex , es =
    cong₂ _∙_ (principal-injective pa pb ea ex) (injective ds′ dt′ es)

  -- What is so of what the terms are read as, the comparison says.

  private
    other : ∀ {a b} → m a ≡ true → m b ≡ true → l a b ≡ false → (a == b) ≡ false → ι b <ᵛ ι a
    other ma mb nlab neab with V.compare (ι-normal ma) (ι-normal mb)
    ... | V.less p = ⊥-elim (true≢false (trans (sym (ι-reflects ma mb p)) nlab))
    ... | V.same e = ⊥-elim (true≢false (trans (sym (equal-intro (ι-injective ma mb e))) neab))
    ... | V.more p = p

  complete : ∀ {a x b y} → Principal (a ∙ x) → Principal (b ∙ y) →
             ⟨ ι a , ⟦ x ⟧ ⟩≺⟨ ι b , ⟦ y ⟧ ⟩ → phiBelow (a ∙ x) (b ∙ y) ≡ true
  complete-lex : ∀ {s t} → Term s → Term t → ⟦ s ⟧ <ᵛ ⟦ t ⟧ → lexPhi s t ≡ true
  complete-belowOne : ∀ {s b y} → Term s → Principal (b ∙ y) →
                      ⟦ s ⟧ <ᵛ φ⟨ ι b , ⟦ y ⟧ ⟩ → belowOne s (b ∙ y) ≡ true
  complete-oneBelow : ∀ {a x t} → Principal (a ∙ x) → Term t →
                      φ⟨ ι a , ⟦ x ⟧ ⟩ <ᵛ ⟦ t ⟧ → oneBelow (a ∙ x) t ≡ true

  complete {a} {x} {b} {y} pa pb p with parts pa | parts pb
  ... | ma , dx , _ | mb , dy , uy with decide (l a b)
  ...   | inj₁ lab =
    by-then (both-intro ma mb) (by-then lab (complete-belowOne dx pb (fst-below (ι-keeps ma mb lab) p)))
  ...   | inj₂ nlab with decide (a == b)
  ...     | inj₁ eab =
    by-then (both-intro ma mb) (by-else nlab (by-then eab (complete-lex dx dy (snd-below p′))))
    where
      p′ : ⟨ ι a , ⟦ x ⟧ ⟩≺⟨ ι a , ⟦ y ⟧ ⟩
      p′ = subst (λ c → ⟨ ι a , ⟦ x ⟧ ⟩≺⟨ c , ⟦ y ⟧ ⟩) (cong ι (sym (same eab))) p
  ...     | inj₂ neab =
    by-then (both-intro ma mb) (by-else nlab (by-else neab
      (by-then (ι-reflects mb ma ba) (complete-oneBelow pa dy (arg-below ba (unfixed-sound mb dy uy) p)))))
    where
      ba : ι b <ᵛ ι a
      ba = other ma mb nlab neab

  complete-lex {atom _} {(b ∙ y) ∙ t} _ _ _ = refl
  complete-lex {atom _} {atom _} _ _ ()
  complete-lex {atom _} {atom _ ∙ _} _ (term ()) _
  complete-lex {atom _ ∙ _} (term ()) _ _
  complete-lex {(a ∙ x) ∙ s} {atom _} _ _ ()
  complete-lex {(a ∙ x) ∙ s} {atom _ ∙ _} _ (term ()) _
  complete-lex {(a ∙ x) ∙ s} {(b ∙ y) ∙ t} ds dt p with entries ds | entries dt | split< p
  ... | pa , _ , _ | pb , _ , _ | inj₁ q = by-then (complete pa pb q) refl
  ... | pa , _ , ds′ | pb , _ , dt′ | inj₂ (ea , ex , q) with decide (phiBelow (a ∙ x) (b ∙ y))
  ...   | inj₁ e = by-then e refl
  ...   | inj₂ e =
    by-else e (by-then (equal-intro (principal-injective pa pb ea ex)) (complete-lex ds′ dt′ q))

  complete-belowOne {atom _} _ _ _ = refl
  complete-belowOne {atom _ ∙ _} (term ()) _ _
  complete-belowOne {(a ∙ x) ∙ s} ds pb p with entries ds | split< p
  ... | pa , _ | inj₁ q = by-then (complete pa pb q) refl
  ... | _ | inj₂ (_ , _ , ())

  complete-oneBelow {t = atom _} _ _ ()
  complete-oneBelow {t = atom _ ∙ _} _ (term ()) _
  complete-oneBelow {a} {x} {(b ∙ y) ∙ t} pa dt p with entries dt | split< p
  ... | pb , _ | inj₁ q = by-then (complete pa pb q) refl
  ... | pb , _ , dt′ | inj₂ (ea , ex , q) with decide (phiBelow (a ∙ x) (b ∙ y))
  ...   | inj₁ e = by-then e refl
  ...   | inj₂ e =
    by-else e (by-then (equal-intro (principal-injective pa pb ea ex)) (nonEmpty-complete dt′ q))

  -- Every normal form whose indices are read from members is read from a
  -- term.

  data Indexed : T → Set where
    𝟎ᵢ : Indexed 𝟎
    φᵢ : ∀ {a b c} → Σ Tree (λ i → m i ≡ true × ι i ≡ a) → Indexed b → Indexed c →
         Indexed (φ⟨ a , b ⟩+ c)

  unfixed-complete : ∀ {i y} → m i ≡ true → Term y → Unfixed (ι i) ⟦ y ⟧ → unfixed i y ≡ true
  unfixed-complete {y = atom _} _ _ _ = refl
  unfixed-complete {y = atom _ ∙ _} _ (term ()) _
  unfixed-complete {i} {(b ∙ z) ∙ rest} mi dy u with entries dy | decide (rest == Nil)
  ... | _ | inj₂ q = by-else q refl
  ... | pb , _ | inj₁ q with decide (l i b)
  ...   | inj₂ nlib = by-then q (by-else nlib refl)
  ...   | inj₁ lib =
    ⊥-elim (V.unfixed (only (cong ⟦_⟧ (same q)) u) (ι-keeps mi (proj₁ (parts pb)) lib))

  bound-complete : ∀ {i y r} → Principal (i ∙ y) → Term r →
                   lead ⟦ r ⟧ ≤ᵛ φ⟨ ι i , ⟦ y ⟧ ⟩ → boundedBy phiBelow (i ∙ y) r ≡ true
  bound-complete {r = atom _} _ _ _ = refl
  bound-complete {r = atom _ ∙ _} _ (term ()) _
  bound-complete {i} {y} {(j ∙ w) ∙ r} pi dr le with entries dr | le
  ... | pj , _ | inj₂ e with φ-injective e
  ...   | ea , ew , _ = by-then (equal-intro (principal-injective pj pi ea ew)) refl
  bound-complete {i} {y} {(j ∙ w) ∙ r} pi dr le | pj , _ | inj₁ p with decide ((j ∙ w) == (i ∙ y))
  ...   | inj₁ q = by-then q refl
  ...   | inj₂ q = by-else q (complete pj pi (heads p))

  onto : ∀ {x} → Normal x → Indexed x → Σ Tree λ t → Term t × ⟦ t ⟧ ≡ x
  onto V.𝟎 𝟎ᵢ = Nil , term (self Nil) , refl
  onto φ⟨ _ , nb ⟩+ nc [ u , le ] (φᵢ (i , mi , refl) ib ic) with onto nb ib | onto nc ic
  ... | y , dy , refl | r , dr , refl =
    (i ∙ y) ∙ r , term (both-intro pi (both-intro (bound-complete (principal pi) dr le) (Term.accepted dr))) , refl
    where
      pi : phiIn (i ∙ y) ≡ true
      pi = both-intro mi (both-intro (Term.accepted dy) (unfixed-complete mi dy u))

  -- Below φ(c, 0).

  below : ∀ {c} → (∀ {i} → m i ≡ true → ι i <ᵛ c) → ∀ {t} → Term t → ⟦ t ⟧ <ᵛ φ⟨ c , 𝟎 ⟩
  below h {atom _} _ = zero<
  below h {atom _ ∙ _} (term ())
  below h {(a ∙ x) ∙ s} d with entries d
  ... | pa , _ with parts pa
  ...   | ma , dx , _ = head< (fst< (h ma) (below h dx))

  indexed : ∀ {c} → (∀ {y} → Normal y → y <ᵛ c → Σ Tree λ i → m i ≡ true × ι i ≡ y) →
            ∀ {x} → Normal x → x <ᵛ φ⟨ c , 𝟎 ⟩ → Indexed x
  indexed h V.𝟎 _ = 𝟎ᵢ
  indexed h (φ⟨ na , nb ⟩+ nc [ _ , le ]) p with below-φ0 p
  ... | a< , b< = φᵢ (h na a<) (indexed h nb b<) (indexed h nc (rest-below _ le (heads p)))

-- The theorems.

module _ {m l} where
  open Programs m l

  -- The terms over a read order are read.
  terms : Reading m l → Reading phiTerms phiTermOrder
  terms r = record
    { read = ⟦_⟧
    ; normal = λ {t} e → normal (from t e)
    ; injective = λ {s} {t} ds dt → injective (from s ds) (from t dt)
    ; keeps = λ {s} {t} ds dt e → sound-lex (from s ds) (from t dt) (trans (lexPhi-is s t) e)
    ; reflects = λ {s} {t} ds dt p →
        trans (sym (lexPhi-is s t)) (complete-lex (from s ds) (from t dt) p)
    }
    where
      open Terms r
      from : ∀ t → phiTerms t ≡ true → Term t
      from t e = term (trans (descending-is t) e)

  -- If the indices are read as the ordinals below c, the terms are read
  -- as those below φ(c, 0).
  exactly : ∀ {r : Reading m l} {c} → Exactly r c → Exactly (terms r) φ⟨ c , 𝟎 ⟩
  exactly {r} e = record
    { bounded = λ {t} d → below bounded (term (trans (descending-is t) d))
    ; onto = λ n p → reached (onto n (indexed onto′ n p))
    }
    where
      open Terms r
      open Exactly e renaming (onto to onto′)
      reached : ∀ {x} → Σ Tree (λ t → Term t × ⟦ t ⟧ ≡ x) → Σ Tree λ t → phiTerms t ≡ true × ⟦ t ⟧ ≡ x
      reached (t , term d , e) = t , trans (sym (descending-is t)) d , e
