-- | The language as written.
module Surface.Syntax
  ( Name
  , Exp (..)
  , Pat (..)
  , Decl (..)
  ) where

import Data.Text (Text)

type Name = Text

data Exp
  = EVar Name
  | EAtom Text
  | ENum Int
  | EList [Exp]
  | ECons Exp Exp
  | -- | An atom applied to arguments: the list of the atom and them.
    ECon Text [Exp]
  | ELam Name Exp
  | EApp Exp Exp
  | ELet Name Exp Exp
  | ELetRec Name Exp Exp
  | ECase Exp [(Pat, Exp)]
  | EIf Exp Exp Exp
  | EEq Exp Exp
  deriving stock (Eq, Show)

data Pat
  = PVar Name
  | PWild
  | PAtom Text
  | PNum Int
  | PList [Pat]
  | PCons Pat Pat
  | PCon Text [Pat]
  deriving stock (Eq, Show)

data Decl = Decl
  { recursive :: Bool
  , name :: Name
  , body :: Exp
  }
  deriving stock (Eq, Show)
