-- | Files: definitions to evaluate, names to give, theorems to prove, and
-- other files to take all of those from.
module Script.Load
  ( Loaded (..)
  , load
  , loadMore
  , loadSource
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT, except, runExceptT, throwE)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, modify, runStateT)
import Data.Bifunctor (first)
import Data.Functor.Identity (runIdentity)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import System.FilePath (normalise, takeDirectory, (<.>), (</>))

import Kernel.Thm (Rule (Cited), Thm, by)
import Script.Elaborate (Scope (..))
import Script.Elaborate qualified as Elaborate
import Script.Run
import Surface.Compile (define)
import Surface.Parser (parseProgram)
import Surface.Syntax

data Loaded = Loaded
  { context :: Context
  -- ^ What the file declares, and what the files it imports do.
  , origins :: Map (Text, Name) FilePath
  -- ^ The file that declared each of those names, by kind of declaration.
  , proved :: [(Name, Thm)]
  -- ^ The file's own theorems, latest first.
  }

-- | Checking files, remembering those already checked.
type Loading m = ExceptT Text (StateT (Map FilePath Loaded) m)

-- | Check a file, and the files it imports, each once. The first argument
-- gives the text of a file; a definition may use the given step budget.
load :: Monad m => (FilePath -> m (Maybe Text)) -> Int -> FilePath -> m (Either Text Loaded)
load textOf budget path = evalStateT (runExceptT (checking textOf budget (normalise path))) mempty

-- | Check a file as 'load' does, but for the files already checked, given
-- by path; return those and the files checked now.
loadMore
  :: Monad m
  => (FilePath -> m (Maybe Text))
  -> Int
  -> Map FilePath Loaded
  -> FilePath
  -> m (Either Text (Map FilePath Loaded))
loadMore textOf budget checked path = do
  (outcome, after) <- runStateT (runExceptT (checking textOf budget (normalise path))) checked
  pure (after <$ outcome)

-- | Check a file, and the files it imports, unless checked already.
checking :: forall m. Monad m => (FilePath -> m (Maybe Text)) -> Int -> FilePath -> Loading m Loaded
checking textOf budget = file []
  where
    file :: [FilePath] -> FilePath -> Loading m Loaded
    file importers path
      | path `elem` importers = throwE (Text.pack path <> " imports itself, directly or not")
      | otherwise =
          lift get >>= \checked -> case Map.lookup path checked of
            Just loaded -> pure loaded
            Nothing -> do
              text <- lift (lift (textOf path)) >>= maybe (throwE ("cannot read " <> Text.pack path)) pure
              decls <- except (parseProgram path text)
              loaded <- foldM (declare (path : importers) path) nothing decls
              lift (modify (Map.insert path loaded))
              pure loaded

    nothing = Loaded (Context mempty mempty mempty mempty) mempty []

    declare :: [FilePath] -> FilePath -> Loaded -> Decl -> Loading m Loaded
    declare importers path loaded = \case
      Import target -> do
        imported <- file importers (normalise (takeDirectory path </> Text.unpack target <.> "px"))
        let shared = Map.toList (Map.intersectionWith (,) loaded.origins imported.origins)
        case [(name, here, there) | ((_, name), (here, there)) <- shared, here /= there] of
          (name, here, there) : _ ->
            complain (name <> " is declared in both " <> Text.pack here <> " and " <> Text.pack there)
          [] -> pure (Loaded (both loaded.context imported.context) (loaded.origins <> imported.origins) loaded.proved)
      Def recursive name body -> do
        defined <- about name (define budget globals recursive name body)
        declared "def" name (Context defined notations abbreviations theorems)
      Notation name params body -> do
        notation <- about name (Elaborate.notation closed params body)
        declared "notation" name (Context globals (Map.insert name notation notations) abbreviations theorems)
      Define name params body -> do
        abbreviation <- about name (Elaborate.abbreviation closed params body)
        declared "define" name (Context globals notations (Map.insert name abbreviation abbreviations) theorems)
      Theorem name written script -> do
        statement <- about name (Elaborate.formula closed written)
        unnamed <- about name (prove loaded.context statement script)
        thm <- about name (first (const "cannot be named") (by (Cited name unnamed)))
        added <- declared "theorem" name (Context globals notations abbreviations (Map.insert name thm theorems))
        pure (Loaded added.context added.origins ((name, thm) : loaded.proved))
      where
        Context globals notations abbreviations theorems = loaded.context
        closed = Scope globals notations abbreviations mempty mempty
        complain :: Text -> Loading m a
        complain message = throwE (Text.pack path <> ": " <> message)
        about :: Name -> Either Text a -> Loading m a
        about name = except . first (\message -> Text.pack path <> ": " <> name <> ": " <> message)
        declared kind name context = case Map.lookup (kind, name) loaded.origins of
          Just origin | origin == path -> complain (name <> " is already declared")
          Just origin -> complain (name <> " is already declared, in " <> Text.pack origin)
          Nothing -> pure (Loaded context (Map.insert (kind, name) path loaded.origins) loaded.proved)

    both (Context g n a t) (Context g' n' a' t') = Context (g <> g') (n <> n') (a <> a') (t <> t')

-- | Check a text that imports nothing.
loadSource :: Int -> FilePath -> Text -> Either Text Loaded
loadSource budget path text = runIdentity (load only budget path)
  where
    only asked = pure (if asked == normalise path then Just text else Nothing)
