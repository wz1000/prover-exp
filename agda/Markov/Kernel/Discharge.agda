{-# OPTIONS --safe #-}

module Markov.Kernel.Discharge where

open import Data.List using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Kernel.Rules as Rules
open import Shared.Kernel.Step as Step using (fresh; checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax as Syntax
open import Base.Consistency.Consistency as Consistency using (Valid; sound; wherever)
open import Shared.Semantics.Model as Model using (⟦_⟧)

private
  variable
    g d h k : Hyps
    p : Fm 0

  -- The translated context can contain extra copies of the axiom.
  data Inserts : Hyps → Hyps → Set where
    empty : Inserts [] []
    keep : Inserts h g → Inserts (p ∷ h) (p ∷ g)
    extra : Inserts h g → Inserts (markovNil ∷ h) g

  join : Inserts h g → Inserts k d → Inserts (h ++ k) (g ++ d)
  join empty b = b
  join (keep a) b = keep (join a b)
  join (extra a) b = extra (join a b)

  remove : ∀ p → Inserts h g → Inserts (delete p h) (delete p g)
  remove p empty = empty
  remove p (keep {p = q} a) with q ≟ᶠ p
  ... | yes _ = remove p a
  ... | no _ = keep (remove p a)
  remove p (extra a) with markovNil ≟ᶠ p
  ... | yes _ = remove p a
  ... | no _ = extra (remove p a)

  avoids : ∀ x → Inserts h g → Every (Fresh x) g → Every (Fresh x) h
  avoids x empty [] = []
  avoids x (keep a) (f ∷ fs) = f ∷ avoids x a fs
  avoids x (extra a) fs = fresh x markovNil refl ∷ avoids x a fs

  closed : Inserts h [] → delete markovNil h ≡ []
  closed empty = refl
  closed (extra a) = closed a

  insert : ∀ {P : Fm 0 → Set} → P markovNil → Inserts h g → Every P g → Every P h
  insert m empty [] = []
  insert m (keep a) (p ∷ ps) = p ∷ insert m a ps
  insert m (extra a) ps = m ∷ insert m a ps

  erase : g ⊢[ withMP ] p → Σ[ h ∈ Hyps ] Inserts h g × (h ⊢ p)
  erase markov = _ , extra empty , assume markovNil
  erase (assume p) = _ , keep empty , assume p
  erase (impI p d) with erase d
  ... | _ , a , u = _ , remove p a , impI p u
  erase (impE d e) with erase d | erase e
  ... | _ , a , u | _ , b , v = _ , join a b , impE u v
  erase (andI d e) with erase d | erase e
  ... | _ , a , u | _ , b , v = _ , join a b , andI u v
  erase (andE1 d) with erase d
  ... | _ , a , u = _ , a , andE1 u
  erase (andE2 d) with erase d
  ... | _ , a , u = _ , a , andE2 u
  erase (orI1 d q) with erase d
  ... | _ , a , u = _ , a , orI1 u q
  erase (orI2 p d) with erase d
  ... | _ , a , u = _ , a , orI2 p u
  erase (orE {p = p} {q = q} d e f) with erase d | erase e | erase f
  ... | _ , a , u | _ , b , v | _ , c , w =
    _ , join a (join (remove p b) (remove q c)) , orE u v w
  erase (botE p d) with erase d
  ... | _ , a , u = _ , a , botE p u
  erase (allI x fs d) with erase d
  ... | _ , a , u = _ , a , allI x (avoids x a fs) u
  erase (allE t d) with erase d
  ... | _ , a , u = _ , a , allE t u
  erase (exI q t d) with erase d
  ... | _ , a , u = _ , a , exI q t u
  erase (exE x {q} d e fq fr fs) with erase d | erase e
  ... | _ , a , u | _ , b , v =
    let rest = remove (instantiate (var (free x)) q) b
     in _ , join a rest , exE x u v fq fr (avoids x rest fs)
  erase (refl′ t) = _ , empty , refl′ t
  erase (subst′ m d e) with erase d | erase e
  ... | _ , a , u | _ , b , v = _ , join a b , subst′ m u v
  erase (pairInj1 d) with erase d
  ... | _ , a , u = _ , a , pairInj1 u
  erase (pairInj2 d) with erase d
  ... | _ , a , u = _ , a , pairInj2 u
  erase (clash d c) with erase d
  ... | _ , a , u = _ , a , clash u c
  erase (eqDec s t) = _ , empty , eqDec s t
  erase (induct m d e) with erase d | erase e
  ... | _ , a , u | _ , b , v = _ , join a b , induct m u v
  erase (fold q ts l d) with erase d
  ... | _ , a , u = _ , a , fold q ts l u
  erase (unfold′ d l) with erase d
  ... | _ , a , u = _ , a , unfold′ u l
  erase (evalRun n r c eq) = _ , empty , evalRun n r c eq

discharge : [] ⊢[ withMP ] p → [] ⊢ Imp markovNil p
discharge d with erase d
... | h , a , u with impI markovNil u
... | result rewrite closed a = result

conditional-proof : ∀ π → checkMarkov π ≡ just ([] ⊦ p) → [] ⊢ Imp markovNil p
conditional-proof π ok = discharge (replay-derives π ok)

valid-given-axiom : (∀ η → ⟦ markovNil ⟧ η) → g ⊢[ withMP ] p → Valid g p
valid-given-axiom ax d with erase d
... | _ , added , base = λ where
  .wherever η hs → sound base .wherever η (insert (ax η) added hs)

extend : g ⊢ p → g ⊢[ withMP ] p
extend (assume p) = assume p
extend (impI p d) = impI p (extend d)
extend (impE d e) = impE (extend d) (extend e)
extend (andI d e) = andI (extend d) (extend e)
extend (andE1 d) = andE1 (extend d)
extend (andE2 d) = andE2 (extend d)
extend (orI1 d q) = orI1 (extend d) q
extend (orI2 p d) = orI2 p (extend d)
extend (orE d e f) = orE (extend d) (extend e) (extend f)
extend (botE p d) = botE p (extend d)
extend (allI x fs d) = allI x fs (extend d)
extend (allE t d) = allE t (extend d)
extend (exI q t d) = exI q t (extend d)
extend (exE x d e fq fr fs) = exE x (extend d) (extend e) fq fr fs
extend (refl′ t) = refl′ t
extend (subst′ m d e) = subst′ m (extend d) (extend e)
extend (pairInj1 d) = pairInj1 (extend d)
extend (pairInj2 d) = pairInj2 (extend d)
extend (clash d c) = clash (extend d) c
extend (eqDec s t) = eqDec s t
extend (induct m d e) = induct m (extend d) (extend e)
extend (fold q ts l d) = fold q ts l (extend d)
extend (unfold′ d l) = unfold′ (extend d) l
extend (evalRun n r c eq) = evalRun n r c eq

apply-markov : [] ⊢ Imp markovNil p → [] ⊢[ withMP ] p
apply-markov d = impE (extend d) markov
