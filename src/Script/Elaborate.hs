-- | From terms and formulas as written to those of the kernel.
--
-- A name becomes a variable only by being in scope, and a bound variable
-- only by abstracting such a name.
module Script.Elaborate
  ( Scope (..)
  , Notation
  , notation
  , Abbreviation
  , abbreviation
  , term
  , formula
  , shape
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, modify, put, runStateT)
import Data.List (elemIndex, nub)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import DeBruijn (EmptyCtx, absurdIdx)

import Encode qualified
import Kernel.Formula
import Kernel.Tree
import Surface.Compile (Globals, compileIn)
import Surface.Syntax (Formula (..), Term (..))

data Scope = Scope
  { globals :: Globals
  , notations :: Map Name Notation
  , abbreviations :: Map Name Abbreviation
  , encoded :: Map Name Encode.Theorem
  -- ^ The theorems proved, as trees.
  , terms :: Map Name Tm0
  -- ^ Names given to trees.
  , variables :: Set Name
  }

-- | A tree over numbered places for its arguments.
data Notation = Notation Int Tm0

-- | A formula over numbered places for its arguments.
data Abbreviation = Abbreviation Int Fm0

place :: Int -> Name
place i = Text.pack ('$' : show i)

-- | The parameters, as places.
places :: [Name] -> V EmptyCtx -> Tm0
places params = \case
  Bound i -> absurdIdx i
  Free v -> free (maybe v place (elemIndex v params))

-- | Places, as the arguments given.
arguments :: [Tm0] -> V EmptyCtx -> Tm0
arguments args = \case
  Bound i -> absurdIdx i
  Free v -> Map.findWithDefault (free v) v given
  where
    given = Map.fromList (zip (map place [0 ..]) args)

notation :: Scope -> [Name] -> Term -> Either Text Notation
notation scope params body = do
  t <- term scope{variables = Set.fromList params, terms = mempty} body
  pure (Notation (length params) (t >>= places params))

abbreviation :: Scope -> [Name] -> Formula -> Either Text Abbreviation
abbreviation scope params body = do
  p <- formula scope{variables = Set.fromList params, terms = mempty} body
  pure (Abbreviation (length params) (subst (places params) p))

term :: Scope -> Term -> Either Text Tm0
term scope t = fst <$> runStateT (termIn False scope t) (Unknowns 0 [])

formula :: Scope -> Formula -> Either Text Fm0
formula scope p = fst <$> runStateT (formulaIn False scope p) (Unknowns 0 [])

-- | A formula that says what shape a hypothesis has. A wildcard stands
-- for any tree, and so does a name that means nothing here: the names
-- are returned, to be given to what they turn out to stand for. Both
-- become variables whose names begin with a question mark.
shape :: Scope -> Formula -> Either Text (Fm0, [Name])
shape scope p = do
  (q, unknowns) <- runStateT (formulaIn True scope p) (Unknowns 0 [])
  pure (q, nub (reverse unknowns.named))

data Unknowns = Unknowns
  { wildcards :: Int
  , named :: [Name]
  }

type Elaborate = StateT Unknowns (Either Text)

refuse :: Text -> Elaborate a
refuse = lift . Left

termIn :: Bool -> Scope -> Term -> Elaborate Tm0
termIn shaping scope = go
  where
    go = \case
      TVar x
        | Just named <- Map.lookup x scope.terms -> pure named
        | x `Set.member` scope.variables -> pure (free x)
        | Just value <- Map.lookup x scope.globals -> pure (embed value)
        | shaping -> do
            modify (\u -> Unknowns u.wildcards (x : u.named))
            pure (free ("?" <> x))
        | otherwise -> refuse ("unknown variable " <> x)
      TAtom a -> pure (Atom a)
      TNum n -> pure (numeral n)
      TList ts -> list <$> traverse go ts
      TCons a b -> (:.) <$> go a <*> go b
      TCon c ts -> list . (Atom c :) <$> traverse go ts
      TCode names e -> embed <$> lift (compileIn scope.globals names e)
      TCall name args -> case Map.lookup name scope.notations of
        Just (Notation arity body)
          | arity == length args -> (\given -> body >>= arguments given) <$> traverse go args
          | otherwise -> refuse (name <> " takes " <> Text.pack (show arity) <> " arguments")
        Nothing -> refuse ("no notation " <> name)
      TProofOf name -> do
        theorem <- proved name
        either (\rule -> refuse ("the proof of " <> name <> " is refused at " <> rule)) (pure . embed) theorem.proof
      TBundleOf name -> embed . (.certificate) <$> proved name
      TNumberedBundleOf name -> embed . (.numbered) <$> proved name
      TStatementOf name -> embed . (.statement) <$> proved name
      TWild
        | shaping -> do
            u <- get
            put (Unknowns (u.wildcards + 1) u.named)
            pure (free (Text.pack ("?_" <> show u.wildcards)))
        | otherwise -> refuse "a wildcard can only stand in the shape of a hypothesis"
    proved name = maybe (refuse ("no theorem " <> name)) pure (Map.lookup name scope.encoded)

formulaIn :: Bool -> Scope -> Formula -> Elaborate Fm0
formulaIn shaping = go
  where
    go scope = \case
      FEqual a b -> Equal <$> tm a <*> tm b
      FEval k r c v -> Eval <$> tm k <*> tm r <*> tm c <*> tm v
      FType n a b -> EqType n <$> tm a <*> tm b
      FMember n ty a b -> EqMember n <$> tm ty <*> tm a <*> tm b
      FCall name args -> case Map.lookup name scope.abbreviations of
        Just (Abbreviation arity body)
          | arity == length args -> (\given -> subst (arguments given) body) <$> traverse tm args
          | otherwise -> refuse (name <> " takes " <> Text.pack (show arity) <> " arguments")
        Nothing -> refuse ("no formula is defined as " <> name)
      FFalse -> pure Bot
      FNot p -> (`Imp` Bot) <$> go scope p
      FAnd p q -> And <$> go scope p <*> go scope q
      FOr p q -> Or <$> go scope p <*> go scope q
      FImp p q -> Imp <$> go scope p <*> go scope q
      FAll names p -> quantify All names <$> go (binding names scope) p
      FEx names p -> quantify Ex names <$> go (binding names scope) p
      where
        tm = termIn shaping scope
    binding names scope =
      scope
        { variables = foldr Set.insert scope.variables names
        , terms = foldr Map.delete scope.terms names
        }
    quantify quantifier names body = foldr (\x p -> quantifier (Hint x) (abstract x p)) body names
