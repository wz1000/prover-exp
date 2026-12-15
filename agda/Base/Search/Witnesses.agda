{-# OPTIONS --safe #-}

module Base.Search.Witnesses where

open import Base.Consistency.Consistency using (consistent)
open import Shared.Kernel.Rules using (withoutMP)
open import Shared.Search.Witnesses

open Consistent withoutMP consistent public
