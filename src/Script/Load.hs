-- | A file: definitions to evaluate, formulas to name, theorems to prove.
module Script.Load
  ( Loaded (..)
  , load
  ) where

import Control.Monad (foldM)
import Data.Bifunctor (first)
import Data.Map.Strict qualified as Map
import Data.Text (Text)

import Kernel.Thm (Thm)
import Script.Elaborate (Scope (..))
import Script.Elaborate qualified as Elaborate
import Script.Run
import Surface.Compile (define)
import Surface.Syntax

data Loaded = Loaded
  { context :: Context
  , proved :: [(Name, Thm)]
  -- ^ Latest first.
  }

-- | Take each declaration in turn. A definition may use a step budget.
load :: Int -> [Decl] -> Either Text Loaded
load budget = foldM declare (Loaded (Context mempty mempty mempty) [])
  where
    declare (Loaded context proved) decl =
      let closed = Scope context.globals context.abbreviations mempty mempty
       in case decl of
            Def recursive name body -> do
              globals <- define budget context.globals recursive name body
              pure (Loaded (Context globals context.abbreviations context.theorems) proved)
            Define name params body -> do
              abbreviation <- about name (Elaborate.abbreviation closed params body)
              let abbreviations = Map.insert name abbreviation context.abbreviations
              pure (Loaded (Context context.globals abbreviations context.theorems) proved)
            Theorem name written script -> do
              statement <- about name (Elaborate.formula closed written)
              thm <- about name (prove context statement script)
              let theorems = Map.insert name thm context.theorems
              pure (Loaded (Context context.globals context.abbreviations theorems) ((name, thm) : proved))
    about name = first (\message -> name <> ": " <> message)
