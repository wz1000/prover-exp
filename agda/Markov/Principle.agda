{-# OPTIONS --safe #-}

module Markov.Principle where

open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Continuity using (markov-for-evaluation) public
import Syntax as S

-- The unrestricted depth version uses no type predicates.
raw-markov : S.Fm 0
raw-markov = S.All (S.All (S.Imp (S.Imp (S.Imp w S.Bot) S.Bot) w))
  where
    w : S.Fm 2
    w = S.Ex (S.Eval (S.var (S.bound 0F)) S.Nil (S.var (S.bound 2F)) (S.var (S.bound 1F)))

data Principle : S.Fm 0 → Set where
  raw : Principle raw-markov
  numeric : Principle markov-for-evaluation
