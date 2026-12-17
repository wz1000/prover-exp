{-# OPTIONS --safe #-}

open import Shared.Comprehension.Names

module Shared.Comprehension.Model (em : EM) where

open import Data.Bool using (T)
open import Data.Empty using (⊥)
open import Data.Integer using (+_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no; ¬_)

open import Shared.Accessibility.Countermodels using (A; module Assign)
open import Shared.Agreement.Comprehension using (premise)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (_·_⇓_)
import Shared.Semantics.Model as M

module Construction (ground : Tree → Tree → Set) where
  open Classical em ground
  open M using (_↔_)

  cell : Tree → Set
  cell (a ∙ x) = T (name a x)
  cell (atom _) = ⊥

  module Assignment = Assign (λ x y → x ≡ y × cell x)
    (λ { (refl , h) → refl , h })
    (λ { (refl , h) (refl , _) → refl , h })

  module Laws (entry : Tree → Tree → Set)
    (get : ∀ a x → entry a x → T (name a x))
    (put : ∀ a x → T (name a x) → entry a x) where

    read : ∀ p x s → entry (section Zero p s) x → Holds p x (names s)
    read p x s h = reflect (Holds p x (names s)) (get (section Zero p s) x h)

    write : ∀ p x s → Holds p x (names s) → entry (section Zero p s) x
    write p x s h = put (section Zero p s) x (quote-bit (Holds p x (names s)) h)

    E : Tree → Tree → Tree → Set
    E p x s = entry (section Zero p s) x

    laws :
      ( (∀ x s → ¬ E (atom "Empty") x s)
      × (∀ x a s → E (atom "Head") x (a ∙ s) ↔ entry a x)
      × (∀ p x a s → E (atom "Skip" ∙ p) x (a ∙ s) ↔ E p x s)
      × (∀ f p x s → E (atom "Pull" ∙ f ∙ p) x s ↔ (Σ[ y ∈ Tree ] (f · x ⇓ y) × E p y s))
      × (∀ p q x s → E (atom "If" ∙ p ∙ q) x s ↔ (E p x s → E q x s))
      × (∀ p x s → E (atom "Objects" ∙ p) x s ↔ (∀ y → E p (y ∙ x) s))
      ) × (∀ p x s → E (atom "Classes" ∙ p) x s ↔ (∀ a → E p x (a ∙ s)))
    laws =
      ( (λ x s → read (atom "Empty") x s)
      , (λ x a s →
          (λ h → put a x (read (atom "Head") x (a ∙ s) h)) ,
          (λ h → write (atom "Head") x (a ∙ s) (get a x h)))
      , (λ p x a s →
          (λ h → write p x s (read (atom "Skip" ∙ p) x (a ∙ s) h)) ,
          (λ h → write (atom "Skip" ∙ p) x (a ∙ s) (read p x s h)))
      , (λ f p x s →
          let op = atom "Pull" ∙ f ∙ p in
          (λ h → let y , ran , good = read op x s h in y , ran , write p y s good) ,
          (λ { (y , ran , good) → write op x s (y , ran , read p y s good) }))
      , (λ p q x s →
          let op = atom "If" ∙ p ∙ q in
          (λ h arg → write q x s (read op x s h (read p x s arg))) ,
          (λ f → write op x s (λ arg → read q x s (f (write p x s arg)))))
      , (λ p x s →
          let op = atom "Objects" ∙ p in
          (λ h y → write p (y ∙ x) s (read op x s h y)) ,
          (λ f → write op x s (λ y → read p (y ∙ x) s (f y))))
      ) ,
      (λ p x s →
        let op = atom "Classes" ∙ p in
        (λ h a → write p x (a ∙ s) (read op x s h (name a))) ,
        (λ f → write op x s (named-universal p x s (λ a → read p x (a ∙ s) (f a)))))

module Plain = Construction (λ _ _ → ⊥)
module Table = Plain.Assignment
open Classical em (λ _ _ → ⊥)
open M.WithSeed Table.choice

entry : Tree → Tree → Set
entry a x = Memberᴹ (+ 0) A (a ∙ x) (a ∙ x)

get : ∀ a x → entry a x → T (name a x)
get a x m = proj₂ (proj₁ (Table.members (+ 0) _ _) m)

put : ∀ a x → T (name a x) → entry a x
put a x h = proj₂ (Table.members (+ 0) _ _) (refl , h)

decide : ∀ a x → entry a x ⊎ ¬ entry a x
decide a x with em (entry a x)
... | yes h = inj₁ h
... | no h = inj₂ h

valid : ∀ η → ⟦ premise ⟧ η
valid η = A , (Table.formed (+ 0) , decide) , Plain.Laws.laws entry get put
