{-# OPTIONS --safe #-}

module Markov.Search.Witnesses where

open import Markov.Kernel.Discharge using (discharge)
open import Markov.Kernel.Principle using (nil-result)
open import Markov.Kernel.Results using (consistent)
open import Shared.Kernel.Rules using (withMP; impE; assume; markovNil)
open import Shared.Search.Witnesses

open Consistent withMP (λ d → consistent nil-result (impE (discharge d) (assume markovNil))) public
