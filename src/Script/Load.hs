-- | Files with definitions to evaluate, names to give, theorems to prove, and
-- other files to take all of those from.
--
-- A file written for a level can be imported at another: every level in
-- it is raised by the difference ("Surface.Level"), and so are the files
-- it imports that are written for a level; the others are shared. What it
-- declares is then named with the level after an @, as @x\@3@, and it
-- refers to what the raised files declare by the names it gives them as
-- written.
module Script.Load
  ( Loaded (..)
  , Loader
  , load
  , loadAt
  , loadAtWith
  , loadMore
  , loadMoreWith
  , loadSource
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT, except, runExceptT, throwE)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, gets, modify, runStateT)
import Data.Bifunctor (first)
import Data.Functor.Identity (runIdentity)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read qualified as Text
import System.FilePath (isDrive, joinPath, normalise, splitDirectories, takeDirectory, (<.>), (</>))

import Encode qualified
import Kernel.Thm (Logic, Rule (Cited), Thm, byWith, defaultLogic)
import Script.Elaborate (Scope (..))
import Script.Elaborate qualified as Elaborate
import Script.Run
import Surface.Compile (define)
import Surface.Level (raise)
import Surface.Parser (parseProgram)
import Surface.Syntax
import Tactic (Lemmas)

data Loaded = Loaded
  { context :: Context
  -- ^ What the file declares, and what the files it imports do.
  , origins :: Map (Text, Name) FilePath
  -- ^ The file that declared each of those names, by kind of declaration.
  , proved :: [(Name, Thm)]
  -- ^ The file's own theorems, latest first.
  }

-- | Parsed files are shared. Checked files also depend on the logic and level.
data Loader = Loader
  { parsed :: Map FilePath [Decl]
  , checked :: Map (Logic, FilePath, Int) Loaded
  , lemmas :: !Lemmas
  }

instance Semigroup Loader where
  Loader p c l <> Loader p' c' l' = Loader (p <> p') (c <> c') (l <> l')

instance Monoid Loader where
  mempty = Loader mempty mempty mempty

-- Imports are logical paths, including when the source is an in-memory map.
sourcePath :: FilePath -> FilePath
sourcePath = joinPath . reverse . foldl' step [] . splitDirectories . normalise
  where
    step (dir : rest) ".."
      | isDrive dir = dir : rest
      | dir /= ".." = rest
    step dirs dir = dir : dirs

-- | Checking files, remembering those already checked.
type Loading m = ExceptT Text (StateT Loader m)

-- | Check a file, and the files it imports, each once. The first argument
-- gives the text of a file; a definition may use the given step budget.
load :: Monad m => (FilePath -> m (Maybe Text)) -> Int -> FilePath -> m (Either Text Loaded)
load textOf budget = loadAt textOf budget Nothing

-- | Check a file as 'load' does, or at the given level if it is written
-- for one.
loadAt :: Monad m => (FilePath -> m (Maybe Text)) -> Int -> Maybe Int -> FilePath -> m (Either Text Loaded)
loadAt = loadAtWith defaultLogic

loadAtWith :: Monad m => Logic -> (FilePath -> m (Maybe Text)) -> Int -> Maybe Int -> FilePath -> m (Either Text Loaded)
loadAtWith logic textOf budget at path =
  evalStateT (runExceptT (checking logic textOf budget at (sourcePath path))) mempty

-- | Check a file as 'load' does, but for what is already read and
-- checked; return it, and what is read and checked now.
loadMore
  :: Monad m
  => (FilePath -> m (Maybe Text))
  -> Int
  -> Loader
  -> FilePath
  -> m (Either Text (Loaded, Loader))
loadMore = loadMoreWith defaultLogic

loadMoreWith
  :: Monad m
  => Logic
  -> (FilePath -> m (Maybe Text))
  -> Int
  -> Loader
  -> FilePath
  -> m (Either Text (Loaded, Loader))
loadMoreWith logic textOf budget before path = do
  (outcome, after) <- runStateT (runExceptT (checking logic textOf budget Nothing (sourcePath path))) before
  pure ((,after) <$> outcome)

-- | Check a file, at a level if given, and the files it imports, unless
-- checked already.
checking :: forall m. Monad m => Logic -> (FilePath -> m (Maybe Text)) -> Int -> Maybe Int -> FilePath -> Loading m Loaded
checking logic textOf budget at path = case at of
  Nothing -> file [] (path, 0)
  Just n -> written path >>= maybe (throwE (noLevel path)) (\(w, _) -> file [] (path, n - w))
  where
    declarations :: FilePath -> Loading m [Decl]
    declarations path' =
      lift (gets (Map.lookup path' . (.parsed))) >>= \case
        Just decls -> pure decls
        Nothing -> do
          text <- lift (lift (textOf path')) >>= maybe (throwE ("cannot read " <> Text.pack path')) pure
          decls <- except (parseProgram path' text)
          lift (modify (\s -> s{parsed = Map.insert path' decls s.parsed}))
          pure decls

    -- The level a file is written for, and what it stands on below it.
    written :: FilePath -> Loading m (Maybe (Int, Maybe Text))
    written path' = (\case Level n below : _ -> Just (n, below); _ -> Nothing) <$> declarations path'

    noLevel path' = Text.pack path' <> " is written for no level"

    file :: [(FilePath, Int)] -> (FilePath, Int) -> Loading m Loaded
    file importers key@(path', raised)
      | key `elem` importers = throwE (Text.pack path' <> " imports itself, directly or not")
      | otherwise =
          lift (gets (Map.lookup (logic, path', raised) . (.checked))) >>= \case
            Just loaded -> pure loaded
            Nothing -> do
              decls <- declarations path'
              level <- written path'
              decls' <- case (raised, level) of
                (0, _) -> pure decls
                (_, Nothing) -> throwE (noLevel path')
                _ -> except (first ((Text.pack path' <> ": ") <>) (traverse (raise raised) decls))
              seen <- foldM (declare (key : importers) path' raised (maybe 0 fst level)) nothing decls'
              loaded <- renamed raised seen
              lift (modify (\s -> s{checked = Map.insert (logic, path', raised) loaded s.checked}))
              pure loaded

    nothing = Loaded (Context mempty mempty mempty mempty mempty) mempty []

    -- What a file raised by some levels sees: everything named as if
    -- lowered by as many, so that its names as written mean what the
    -- raised files declare.
    imported :: [(FilePath, Int)] -> Int -> Loaded -> FilePath -> Int -> Loading m Loaded
    imported importers raised loaded path' delta = do
      there <- file importers (path', delta) >>= renamed (negate raised)
      let shared = Map.toList (Map.intersectionWith (,) loaded.origins there.origins)
      case [(name, here, other) | ((_, name), (here, other)) <- shared, here /= other] of
        (name, here, other) : _ ->
          throwE (name <> " is declared in both " <> Text.pack here <> " and " <> Text.pack other)
        [] -> pure (Loaded (both loaded.context there.context) (loaded.origins <> there.origins) loaded.proved)

    declare :: [(FilePath, Int)] -> FilePath -> Int -> Int -> Loaded -> Decl -> Loading m Loaded
    declare importers path' raised level loaded = \case
      Import target at' -> do
        let target' = sourcePath (takeDirectory path' </> Text.unpack target <.> "px")
        level' <- fmap fst <$> written target'
        delta <- case (level', at') of
          (Nothing, Nothing) -> pure 0
          (Nothing, Just _) -> throwE (noLevel target')
          (Just _, Nothing) -> pure raised
          (Just w, Just n) -> pure (n - w + raised)
        from target' delta
      Level _ Nothing -> pure loaded
      Level _ (Just below)
        | raised == 0 -> declare importers path' raised level loaded (Import below Nothing)
        | raised > 0 -> from path' (raised - 1)
        | otherwise -> complain ("has nothing below level " <> Text.pack (show level))
      Def recursive name body -> do
        defined <- about name (define budget globals recursive name body)
        declared "def" name (Context defined notations abbreviations theorems encoded)
      Notation name params body -> do
        notation <- about name (Elaborate.notation closed params body)
        declared "notation" name (Context globals (Map.insert name notation notations) abbreviations theorems encoded)
      Define name params body -> do
        abbreviation <- about name (Elaborate.abbreviation closed params body)
        declared "define" name (Context globals notations (Map.insert name abbreviation abbreviations) theorems encoded)
      Theorem name written' script -> do
        statement <- about name (Elaborate.formula closed written')
        known <- lift (gets (.lemmas))
        (unnamed, more) <- about name (proveWithLemmas logic known loaded.context statement script)
        lift (modify (\s -> s{lemmas = more}))
        thm <- about name (first (const "cannot be named") (byWith logic (Cited (atLevel name (level + raised) level) unnamed)))
        let withIt = Context globals notations abbreviations (Map.insert name thm theorems)
        added <- declared "theorem" name (withIt (Map.insert name (Encode.theorem thm) encoded))
        pure (Loaded added.context added.origins ((name, thm) : loaded.proved))
      where
        Context globals notations abbreviations theorems encoded = loaded.context
        closed = Scope globals notations abbreviations encoded mempty mempty
        from = imported importers raised loaded
        complain :: Text -> Loading m a
        complain message = throwE (Text.pack path' <> ": " <> message)
        about :: Name -> Either Text a -> Loading m a
        about name = except . first (\message -> Text.pack path' <> ": " <> name <> ": " <> message)
        declared kind name context = case Map.lookup (kind, name) loaded.origins of
          Just origin | origin == path' -> complain (name <> " is already declared")
          Just origin -> complain (name <> " is already declared, in " <> Text.pack origin)
          Nothing -> pure (Loaded context (Map.insert (kind, name) path' loaded.origins) loaded.proved)

    -- The names of what is loaded, as seen from that many levels higher.
    renamed :: Int -> Loaded -> Loading m Loaded
    renamed 0 loaded = pure loaded
    renamed delta loaded = do
      levels <- lift (gets (Map.mapMaybe (\case Level n _ : _ -> Just n; _ -> Nothing) . (.parsed)))
      let rename kind name = case Map.lookup (kind, name) loaded.origins >>= (`Map.lookup` levels) of
            Nothing -> name
            Just w -> case Text.breakOnEnd "@" name of
              ("", _) -> atLevel name (w + delta) w
              (base, n) | Right (k, "") <- Text.signed Text.decimal n -> atLevel (Text.init base) (k + delta) w
              _ -> name
          keys :: Text -> Map Name a -> Map Name a
          keys kind = Map.mapKeys (rename kind)
          Context globals notations abbreviations theorems encoded = loaded.context
      pure
        Loaded
          { context =
              Context
                (keys "def" globals)
                (keys "notation" notations)
                (keys "define" abbreviations)
                (keys "theorem" theorems)
                (keys "theorem" encoded)
          , origins = Map.mapKeys (\(kind, name) -> (kind, rename kind name)) loaded.origins
          , proved = [(rename "theorem" name, thm) | (name, thm) <- loaded.proved]
          }

    both (Context g n a t e) (Context g' n' a' t' e') = Context (g <> g') (n <> n') (a <> a') (t <> t') (e <> e')

-- | What a file written for level @w@ declares as @name@, at level @k@.
atLevel :: Name -> Int -> Int -> Name
atLevel name k w
  | k == w = name
  | otherwise = name <> "@" <> Text.pack (show k)

-- | Check a text that imports nothing.
loadSource :: Int -> FilePath -> Text -> Either Text Loaded
loadSource budget path text = runIdentity (load only budget path)
  where
    only asked = pure (if asked == sourcePath path then Just text else Nothing)
