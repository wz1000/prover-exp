-- | A file: definitions to evaluate, names to give, theorems to prove.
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
load budget = foldM declare (Loaded (Context mempty mempty mempty mempty) [])
  where
    declare (Loaded context proved) decl =
      let Context globals notations abbreviations theorems = context
          closed = Scope globals notations abbreviations mempty mempty
       in case decl of
            Def recursive name body -> do
              defined <- define budget globals recursive name body
              pure (Loaded (Context defined notations abbreviations theorems) proved)
            Notation name params body -> do
              notation <- about name (Elaborate.notation closed params body)
              pure (Loaded (Context globals (Map.insert name notation notations) abbreviations theorems) proved)
            Define name params body -> do
              abbreviation <- about name (Elaborate.abbreviation closed params body)
              pure (Loaded (Context globals notations (Map.insert name abbreviation abbreviations) theorems) proved)
            Theorem name written script -> do
              statement <- about name (Elaborate.formula closed written)
              thm <- about name (prove context statement script)
              pure (Loaded (Context globals notations abbreviations (Map.insert name thm theorems)) ((name, thm) : proved))
    about name = first (\message -> name <> ": " <> message)
