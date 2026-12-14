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
      | Just xs <- unlist t, not (null xs) = brackets (hsep (punctuate comma (map (go 0) xs)))
    go p t = case t of
      Atom a -> pretty a
      Var v -> var v
      l :. r -> parensIf (p > 0) (go 1 l <+> "::" <+> go 0 r)

parensIf :: Bool -> Doc ann -> Doc ann
parensIf b = if b then parens . align else id

formula :: Fm0 -> Doc ann
formula p = formulaWith (freeVars p) EmptyEnv 0 p

-- Precedences: 0 anything, 1 the left of @→@, 2 of @∨@, 3 of @∧@, 4 atomic.
formulaWith :: Set Name -> Env ctx Name -> Int -> Fm ctx -> Doc ann
formulaWith used names = go
  where
    tm = treeWith (variable names)
    go p fm = case fm of
      Equal s t -> parensIf (p > 3) (tm 1 s <+> "=" <+> tm 1 t)
      Eval k r c v -> parensIf (p > 3) (hang 2 (sep ["Eval", tm 2 k, tm 2 r, tm 2 c, tm 2 v]))
      EqType n a b -> parensIf (p > 3) (same a b <+> "type at" <+> pretty n)
      EqMember n t a b -> parensIf (p > 3) (same a b <+> "in" <+> tm 1 t <+> "at" <+> pretty n)
      Atomic predicate ts -> parensIf (p > 3) (hsep (pretty (show predicate) : map (tm 2) ts))
      Bot -> "⊥"
      And l r -> parensIf (p > 2) (sep [go 3 l, "∧" <+> go 2 r])
      Or l r -> parensIf (p > 1) (sep [go 2 l, "∨" <+> go 1 r])
      Imp l Bot -> "¬" <> go 4 l
      Imp l r -> parensIf (p > 0) (sep [go 1 l, "→" <+> go 0 r])
      All{} -> binder "∀" True p fm
      Ex{} -> binder "∃" False p fm
    same a b
      | a == b = tm 1 a
      | otherwise = tm 1 a <+> "=" <+> tm 1 b
    binder symbol universal p fm =
      let (vars, inner) = quantified universal used names fm
       in parensIf (p > 0) (group (nest 2 (symbol <> hsep vars <> "." <> line <> inner)))

-- | The variables of a run of like quantifiers, and what they govern.
quantified :: Bool -> Set Name -> Env ctx Name -> Fm ctx -> ([Doc ann], Doc ann)
quantified universal used names = \case
  All (Hint hint) body | universal -> bind hint body
  Ex (Hint hint) body | not universal -> bind hint body
  fm -> ([], formulaWith used names 0 fm)
  where
    bind hint body =
      let name = unused used hint
          (vars, inner) = quantified universal (Set.insert name used) (names :> name) body
       in (pretty name : vars, inner)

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
kernelError (Error "MarkovNil: disabled" _) = "MarkovNil is disabled in base PX"
kernelError (Error rule formulas) =
  vsep (("rule" <+> pretty rule <+> "does not apply") : map (indent 2 . formula) formulas)
