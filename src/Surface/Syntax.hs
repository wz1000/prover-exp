-- | The language as written.
module Surface.Syntax
  ( Name
  , Exp (..)
  , Pat (..)
  , Term (..)
  , Formula (..)
  , Fact (..)
  , Naming (..)
  , Tactic (..)
  , Step (..)
  , Decl (..)
  ) where

import Data.Text (Text)

type Name = Text

-- | Programs.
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

-- | Trees, as formulas speak of them.
data Term
  = TVar Name
  | TAtom Text
  | TNum Int
  | TList [Term]
  | TCons Term Term
  | TCon Text [Term]
  | -- | The code of a program whose free variables are the named ones, to
    -- be found in the environment in that order.
    TCode [Name] Exp
  | -- | A notation at arguments.
    TCall Name [Term]
  | -- | The proof of a theorem, made to cite nothing, as a tree for the
    -- checker of the language.
    TProofOf Name
  | TBundleOf Name
  | TNumberedBundleOf Name
  | -- | What a theorem says, as a tree.
    TStatementOf Name
  | -- | In a pattern: any tree.
    TWild
  deriving stock (Eq, Show)

data Formula
  = FEqual Term Term
  | FEval Term Term Term Term
  | -- | Equal types at a level.
    FType Int Term Term
  | -- | Equal members, at a level, of a type.
    FMember Int Term Term Term
  | -- | A defined formula at arguments.
    FCall Name [Term]
  | FFalse
  | FNot Formula
  | FAnd Formula Formula
  | FOr Formula Formula
  | FImp Formula Formula
  | FAll [Name] Formula
  | FEx [Name] Formula
  deriving stock (Eq, Show)

-- | Something already proved, or what follows from such things.
data Fact
  = Known Name
  | MarkovAxiom
  | -- | The hypothesis of this shape, or else a theorem of it.
    The Formula
  | -- | A universal fact at particular trees.
    At Fact [Term]
  | -- | An implication, with its premise supplied.
    From Fact Fact
  deriving stock (Eq, Show)

-- | How to name what comes of taking a fact apart: keep it whole under a
-- name, or name its parts in order, a variable before what it governs.
data Naming
  = Whole Name
  | Parts [Naming]
  deriving stock (Eq, Show)

data Tactic
  = Intro [Name]
  | Exact Fact
  | Assumption
  | -- | Prove a formula, then go on with it as a hypothesis.
    Have Name Formula [Step]
  | Note Name Fact
  | -- | Name a tree.
    Let Name Term
  | -- | Find the hypothesis of a shape, naming it and the trees that
    -- the shape leaves open.
    Find Formula (Maybe Name)
  | Apply Fact
  | Exists [Term]
  | Split
  | Left_
  | Right_
  | Exfalso
  | -- | Take a fact apart.
    Cases Fact (Maybe Naming)
  | -- | The ways a defined predicate can have come to hold, keeping the
    -- named variables as they are.
    Invert Fact [Name]
  | -- | Run an evaluation backwards through so many applications,
    -- keeping the named variables as they are and stopping at calls of
    -- the named functions: of the first, after the call it is given; of
    -- the second, at that one too.
    Symex Fact Int [Name] [Name] [Name]
  | -- | Prove a defined predicate by one of its clauses, with values for
    -- those of its variables that the goal does not settle.
    Constructor (Maybe Text) [(Name, Term)]
  | -- | Evaluate forwards; a closed evaluation is run within the given step
    -- budget, or the default one.
    Evaluate (Maybe Int)
  | -- | Evaluate by cases where a value does not decide how the code
    -- goes, stopping at calls of the named functions of which nothing is
    -- known.
    EvaluateByCases [Name]
  | -- | Rewrite by an equation, right to left if so marked, in the goal
    -- or in the named hypothesis.
    Rewrite Bool Fact (Maybe Name)
  | Induction Name [Name]
  | ByCases Term Term Name
  | Contradiction
  | Reflexivity
  | Symmetry
  deriving stock (Eq, Show)

-- | A tactic, and a proof for each case it leaves if they are given
-- separately.
data Step = Step
  { line :: Int
  , tactic :: Tactic
  , cases :: [[Step]]
  }
  deriving stock (Eq, Show)

data Decl
  = -- | Everything another file declares, by its path less the extension,
    -- from the directory of this one; at the given level, if the file is
    -- written for one.
    Import Text (Maybe Int)
  | -- | The level the file is written for, and the file it stands on one
    -- level below: there, and itself one level down when it is imported
    -- higher.
    Level Int (Maybe Text)
  | Def Bool Name Exp
  | -- | A name for a tree that depends on others.
    Notation Name [Name] Term
  | -- | A name for a formula about some trees.
    Define Name [Name] Formula
  | Theorem Name Formula [Step]
  deriving stock (Eq, Show)
