{-# OPTIONS --safe #-}

module Shared.Ordinals.Binary.Support where

open import Shared.Ordinals.Binary.Forest

Classical : Set₁
Classical = (A : Set) → Dec A

private
  variable
    a b d : ℕ
    x y z h : F
    i : Bit
    r : Signal
    G : Credit

Trace = Index → F
Log = List Bit → F

Seen : Trace → F → Set
Seen f x = ∃ λ k → f k ≡ x

Covers : Trace → Log → Set
Covers f g = ∀ p → Seen f (g p)

external : Plug a i h x y r → Log
external {y = y} _ [] = y
external (right m) (_ ∷ p) = external m p
external (down _ _ m) (_ ∷ p) = external m p
external {y = y} (put _) (_ ∷ _) = y
external {y = y} (lift _ _ _ _) (_ ∷ _) = y

internal : Move x y → Log
internal {y = y} _ [] = y
internal (last m) (_ ∷ p) = internal m p
internal (under _ m) (_ ∷ p) = internal m p
internal (next m _) (O ∷ p) = internal m p
internal (next _ q) (I ∷ p) = external q p
internal {y = y} drop (_ ∷ _) = y
internal {y = y} erase (_ ∷ _) = y
internal {y = y} hide (_ ∷ _) = y
internal {y = y} fade (_ ∷ _) = y
internal {y = y} (tick _) (_ ∷ _) = y

log : Step G y x → Log
log (local m) = internal m
log (grant _ m) = external m

Limited : Trace → ℕ → F → F → Set
Limited f d y x = ∃ λ (m : E d y x) → Covers f (log m)

data Budget (f : Trace) (d : ℕ) (x : F) : Rank → Set where
  room : ∀ {g} → (∀ k → E d (f k) x → Budget f d (f k) (g k)) → Budget f d x (sup g)

module _ (em : Classical) where
  private
    bad : ¬ W d x → ∃ λ y → E d y x × ¬ W d y
    bad {d} {x} noAcc with em (∃ λ y → E d y x × ¬ W d y)
    ... | yes u = u
    ... | no noBad = ⊥-elim (noAcc (acc all))
      where
      all : ∀ {y} → E d y x → W d y
      all {y} p with em (W d y)
      ... | yes w = w
      ... | no nw = ⊥-elim (noBad (_ , p , nw))

  reflect : (∀ f → Acc (Limited f d) x) → W d x
  reflect {d} {x} every with em (W d x)
  ... | yes w = w
  ... | no p = ⊥-elim (contra 0 (every f))
    where
    run : ℕ → ∃ λ y → ¬ W d y
    run zero = x , p
    run (suc n) = let y , _ , r = bad (proj₂ (run n)) in y , r

    step : ∀ n → E d (proj₁ (run (suc n))) (proj₁ (run n))
    step n = proj₁ (proj₂ (bad (proj₂ (run n))))

    f : Trace
    f (n , l) = log (step n) l

    contra : ∀ n → ¬ Acc (Limited f d) (proj₁ (run n))
    contra n (acc rec) = contra (suc n) (rec (step n , λ l → (n , l) , refl))

  pack : ∀ f → W d x → ∃ (Budget f d x)
  pack {d} {x} f (acc rec) = sup (λ k → proj₁ (slot k)) , room λ k → proj₂ (slot k)
    where
    slot : ∀ k → ∃ λ α → E d (f k) x → Budget f d (f k) α
    slot k with em (E d (f k) x)
    ... | no p = stop , λ q → ⊥-elim (p q)
    ... | yes p = let α , h = pack f (rec p) in α , λ _ → h

spend : ∀ {f α} → Budget f d x α → E d y x → Seen f y →
        ∃ λ β → β ◁ α × Budget f d y β
spend (room rec) m (k , refl) = _ , branch k , rec k m
