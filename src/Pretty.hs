-- | Printing trees and formulas.
module Pretty
  ( tree
  , term
  , formula
  , sequent
  , kernelError
  , render
  ) where

import Data.Foldable (toList)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (absurd)
import DeBruijn (Env, lookupEnv, pattern EmptyEnv, pattern (:>))
import Prettyprinter hiding (list)
import Prettyprinter qualified
import Prettyprinter.Render.Text (renderStrict)

import Kernel.Formula
import Kernel.Thm (Error (..), Sequent (..))
import Kernel.Tree

render :: Doc ann -> Text
render = renderStrict . layoutPretty defaultLayoutOptions

tree :: Tree -> Doc ann
tree = treeWith absurd 0

term :: Tm0 -> Doc ann
term = treeWith (variable EmptyEnv) 0

variable :: Env ctx Name -> V ctx -> Doc ann
variable names = \case
  Bound i -> pretty (lookupEnv i names)
  Free x -> pretty x

-- Precedences: 0 anything, 1 the right of @::@, 2 an argument.
treeWith :: (v -> Doc ann) -> Int -> T v -> Doc ann
treeWith var = go
  where
    go p t
      | Just n <- unNumeral t = pretty n
      | Just (Atom c : args@(_ : _)) <- unlist t =
          parensIf (p > 1) (hsep (pretty c : map (go 2) args))
      | Just xs <- unlist t, not (null xs) = Prettyprinter.list (map (go 0) xs)
    go p t = case t of
      Atom a -> pretty a
      Var v -> var v
      l :. r -> parensIf (p > 0) (go 1 l <+> "::" <+> go 0 r)

parensIf :: Bool -> Doc ann -> Doc ann
parensIf b = if b then parens else id

formula :: Fm0 -> Doc ann
formula p = formulaWith (freeVars p) EmptyEnv 0 p

-- Precedences: 0 anything, 1 the left of @→@, 2 of @∨@, 3 of @∧@, 4 atomic.
formulaWith :: Set Name -> Env ctx Name -> Int -> Fm ctx -> Doc ann
formulaWith used names = go
  where
    tm = treeWith (variable names)
    go p = \case
      Equal s t -> parensIf (p > 3) (tm 1 s <+> "=" <+> tm 1 t)
      Eval k r c v -> parensIf (p > 3) (hsep ["Eval", tm 2 k, tm 2 r, tm 2 c, tm 2 v])
      Bot -> "⊥"
      And l r -> parensIf (p > 2) (go 3 l <+> "∧" <+> go 2 r)
      Or l r -> parensIf (p > 1) (go 2 l <+> "∨" <+> go 1 r)
      Imp l Bot -> "¬" <> go 4 l
      Imp l r -> parensIf (p > 0) (go 1 l <+> "→" <+> go 0 r)
      All hint body -> binder "∀" p hint body
      Ex hint body -> binder "∃" p hint body
    binder symbol p (Hint hint) body =
      let name = unused used (Text.takeWhile (/= '#') hint)
       in parensIf (p > 0) $
            symbol <> pretty name <> "." <+> formulaWith (Set.insert name used) (names :> name) 0 body

unused :: Set Name -> Name -> Name
unused used hint = go (0 :: Int)
  where
    go n
      | candidate `Set.member` used = go (n + 1)
      | otherwise = candidate
      where
        candidate = if n == 0 then hint else hint <> Text.pack (show n)

sequent :: Sequent -> Doc ann
sequent s = vsep (map formula (toList s.hyps) <> ["⊢" <+> formula s.concl])

kernelError :: Error -> Doc ann
kernelError (Error rule formulas) =
  vsep (("rule" <+> pretty rule <+> "does not apply") : map (indent 2 . formula) formulas)
