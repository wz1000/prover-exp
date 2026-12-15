-- | Proofs as written: a goal, and steps that reduce it to none.
module Script.Run
  ( Context (..)
  , prove
  , proveWith
  , proveWithLemmas
  , displayFormula
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, unless, when)
import Data.Char (isDigit)
import Data.Foldable (find)
import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (absurd)
import DeBruijn (absurdIdx)
import Numeric (showHex)
import Prettyprinter (Doc, indent, pretty, vsep, (<+>))

import Encode qualified
import Kernel.Code
import Kernel.Definition (Clause (..), clauses)
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Pretty qualified
import Script.Elaborate (Abbreviation, Notation, Scope (..))
import Script.Elaborate qualified as Elaborate
import Script.Match
import Surface.Compile (Globals)
import Surface.Syntax (Fact (..), Formula, Naming (..), Step (..), Term)
import Surface.Syntax qualified as Syntax
import Tactic
import Tactic.Clause
import Tactic.Eval

-- | What a proof may refer to.
data Context = Context
  { globals :: Globals
  , notations :: Map Name Notation
  , abbreviations :: Map Name Abbreviation
  , theorems :: Map Name Thm
  , encoded :: Map Name Encode.Theorem
  -- ^ The same, as trees.
  }

data Goal = Goal
  { facts :: [(Name, Thm)]
  -- ^ What is known, newest first.
  , terms :: [(Name, Tm0)]
  -- ^ Names given to trees.
  , target :: Fm0
  }

-- | Prove a closed formula by a script.
prove :: Context -> Fm0 -> [Step] -> Either Text Thm
prove = proveWith defaultLogic

proveWith :: Logic -> Context -> Fm0 -> [Step] -> Either Text Thm
proveWith logic context statement = fmap fst . proveWithLemmas logic mempty context statement

proveWithLemmas :: Logic -> Lemmas -> Context -> Fm0 -> [Step] -> Either Text (Thm, Lemmas)
proveWithLemmas logic known context statement script = case runWithLemmas logic known (run context (Goal [] [] statement) script) of
  Left e -> Left (Pretty.render (failure e))
  Right result@(thm, _)
    | thm.concl /= statement -> Left "the proof proves something other than what was stated"
    | thm.requires > logic -> Left "the proof requires MarkovNil"
    | not (null thm.hyps) -> Left "the proof rests on something it assumed and never discharged"
    | otherwise -> Right result

run :: Context -> Goal -> [Step] -> Tactic Thm
run context goal [] =
  explaining (<> "\n\n" <> display context goal) (failWith "the proof ends with this still to prove")
run context goal (current : rest) = do
  (thm, used) <- counting (explaining located (execute context goal current.tactic next))
  let given = length current.cases
      complain = explaining located . failWith
  when (given == 0 && used == 0 && not (null rest)) $
    complain "nothing is left to prove, but the proof goes on"
  when (given /= 0 && not (null rest)) $
    complain "the proof goes on after the cases have each been proved"
  when (given /= 0 && used /= given) $
    complain (Text.pack (show used) <> " cases, but " <> Text.pack (show given) <> " proofs")
  pure thm
  where
    next subgoal = do
      i <- count
      case (current.cases, drop i current.cases) of
        ([], _) -> run context subgoal rest
        (_, block : _) -> run context subgoal block
        (_, []) -> failWith "more cases than proofs"
    located message =
      "line " <> Text.pack (show current.line) <> ": " <> message <> "\n\n" <> display context goal

-- | The goal, with named trees and defined functions shown by their
-- names, and other large trees without variables by a mark that is the
-- same for the same tree.
display :: Context -> Goal -> Text
display context goal =
  Pretty.render . indent 2 . vsep $
    [ pretty name <+> ":=" <+> Pretty.term (short 60 (inside name (short named.limit t)))
    | (name, t) <- reverse goal.terms
    ]
      <> [pretty name <+> ":" <+> shown thm.concl | (name, thm) <- reverse goal.facts]
      <> ["⊢" <+> shown goal.target]
  where
    named = labelling ([entry | entry@(_, _ :. _) <- goal.terms] <> functions context)
    shown = showing named
    inside name = \case
      l :. r -> byName others l :. byName others r
      t -> t
      where
        others = filter ((/= name) . fst) named.trees
    byName names t = case (find ((== t) . snd) names, t) of
      (Just (name, _), _) -> free name
      (Nothing, l :. r) -> byName names l :. byName names r
      _ -> t

-- | A formula shown as a goal is, with defined functions by their names.
displayFormula :: Context -> Fm0 -> Doc ann
displayFormula context = showing (labelling (functions context))

functions :: Context -> [(Name, Tm0)]
functions context = [(name, embed value) | (name, value@(Clo _ _)) <- Map.toList context.globals]

-- | Trees shown by their names, those that contain others first, and a
-- number of nodes past which a tree without variables is larger than
-- any of them and is shown by its mark before they are looked for in it.
data Labels = Labels
  { trees :: [(Name, Tm0)]
  , limit :: Int
  }

-- | A tree of more than a hundred million nodes is not named: looking
-- for it would compare it node by node.
labelling :: [(Name, Tm0)] -> Labels
labelling given = Labels (map snd (sortOn (negate . fst) sized)) (max 1000000 (2 * largest + 1000))
  where
    sized = [(n, entry) | entry@(_, t) <- given, let n = sizeUpTo 100000000 t, n <= 100000000]
    largest = maximum (0 : map fst sized)

-- | A formula with the named trees in it shown by their names, the first
-- first, and other large trees without variables by a mark that is the
-- same for the same tree.
showing :: Labels -> Fm0 -> Doc ann
showing named p =
  Pretty.formula . abbreviated 60 $
    foldl
      (\q (name, t) -> maybe q (instantiate (free name)) (occurrences t q))
      (abbreviated named.limit p)
      named.trees
  where
    abbreviated :: Int -> Fm ctx -> Fm ctx
    abbreviated limit = \case
      Equal a b -> Equal (short limit a) (short limit b)
      Atomic predicate ts -> Atomic predicate (map (short limit) ts)
      Bot -> Bot
      And l r -> And (abbreviated limit l) (abbreviated limit r)
      Or l r -> Or (abbreviated limit l) (abbreviated limit r)
      Imp l r -> Imp (abbreviated limit l) (abbreviated limit r)
      All h body -> All h (abbreviated limit body)
      Ex h body -> Ex h (abbreviated limit body)

-- | A term with each tree in it without variables and with more nodes
-- than the limit shown by its mark.
short :: Int -> Tm ctx -> Tm ctx
short limit t = case (traverse (const Nothing) t, t) of
  (Just tree, _)
    | sizeUpTo limit tree > limit -> Atom ("…" <> mark tree)
    | otherwise -> t
  (Nothing, l :. r) -> short limit l :. short limit r
  _ -> t

-- | The number of nodes of a tree, or one more than the bound if it has
-- more. However the tree shares its parts, they are counted apart.
sizeUpTo :: Int -> T v -> Int
sizeUpTo limit = go 0
  where
    go n t
      | n > limit = n
      | l :. r <- t = go (go (n + 1) l) r
      | otherwise = n + 1

-- | A mark for a tree, from some thousands of its nodes, each half of a
-- pair looked at as much as the other.
mark :: Tree -> Text
mark tree = Text.pack (showHex (digest 4096 tree `mod` 65536) "")
  where
    digest :: Int -> Tree -> Int
    digest budget = \case
      _ | budget <= 0 -> 0
      Atom a -> Text.foldl' (\h c -> (h * 33 + fromEnum c) `mod` 1000003) 5381 a
      l :. r ->
        let half = (budget - 1) `div` 2
         in (digest half l * 31 + digest (budget - 1 - half) r * 17 + 7) `mod` 1000003
      Var v -> absurd v

assumed :: Name -> Thm -> Goal -> Goal
assumed name thm goal = Goal ((name, thm) : goal.facts) goal.terms goal.target

-- | A name for a new hypothesis: the given one, or it and a number.
unusedName :: Name -> [(Name, Thm)] -> Name
unusedName base facts = go (0 :: Int)
  where
    go n
      | isJust (lookup candidate facts) = go (n + 1)
      | otherwise = candidate
      where
        candidate = if n == 0 then base else base <> Text.pack (show n)

elaborate :: (Scope -> a -> Either Text b) -> Context -> Goal -> a -> Tactic b
elaborate how context goal written = do
  variables <- namesInUse
  let named = Map.fromList goal.terms
      scope = Scope context.globals context.notations context.abbreviations context.encoded named variables
  either failWith pure (how scope written)

term :: Context -> Goal -> Term -> Tactic Tm0
term = elaborate Elaborate.term

formula :: Context -> Goal -> Formula -> Tactic Fm0
formula = elaborate Elaborate.formula

fact :: Context -> Goal -> Fact -> Tactic Thm
fact context goal = \case
  MarkovAxiom -> rule MarkovNil
  Known name -> case lookup name goal.facts <|> Map.lookup name context.theorems of
    Just thm -> pure thm
    Nothing -> failWith ("nothing is known as " <> name)
  The written -> do
    (wanted, _) <- elaborate Elaborate.shape context goal written
    case find (\thm -> isJust (match wanted thm.concl mempty)) (map snd goal.facts <> Map.elems context.theorems) of
      Just thm -> pure thm
      Nothing -> failWith "no hypothesis or theorem has that shape"
  At general ts -> do
    thm <- fact context goal general
    traverse (term context goal) ts >>= foldM (flip allE) thm
  written@(From _ _) -> do
    let (implication, premises) = spine written []
    major <- fact context goal implication
    traverse (fact context goal) premises >>= supply major
  where
    spine written premises = case written of
      From implication premise -> spine implication (premise : premises)
      _ -> (written, premises)

-- | An implication, perhaps under quantifiers and with several premises,
-- with its first premises supplied. What its variables must be is found
-- from them; one they leave open stays quantified.
supply :: Thm -> [Thm] -> Tactic Thm
supply major minors = do
  (steps, found) <- plan major.concl minors mempty
  (thm, open') <- foldM (carry found) (major, []) steps
  foldM (flip allI) thm open'
  where
    plan p premises found = case (premises, p) of
      ([], _) -> pure ([], found)
      (_, All _ body) -> do
        unknown <- fresh "?"
        (steps, found') <- plan (instantiate (free unknown) body) premises found
        pure (Left unknown : steps, found')
      (premise : others, Imp wanted rest) -> case match wanted premise.concl found of
        Just found' -> do
          (steps, found'') <- plan rest others found'
          pure (Right premise : steps, found'')
        Nothing -> failWith "a fact given is not what the implication asks for"
      _ -> failWith "more facts given than the implication has premises"
    carry found (thm, open') = \case
      Right premise -> (,open') <$> mp thm premise
      Left unknown -> case Map.lookup unknown found of
        Just value -> (,open') <$> allE value thm
        Nothing -> do
          x <- fresh "x"
          (,x : open') <$> allE (free x) thm

-- | A universal formula with unknowns for its variables.
open :: Fm0 -> Tactic ([Name], Fm0)
open = \case
  All _ body -> do
    unknown <- fresh "?"
    (others, inner) <- open (instantiate (free unknown) body)
    pure (unknown : others, inner)
  p -> pure ([], p)

-- | An existential formula with unknowns for its variables.
openExists :: Fm0 -> Tactic ([Name], Fm0)
openExists = \case
  Ex _ body -> do
    unknown <- fresh "?"
    (others, inner) <- openExists (instantiate (free unknown) body)
    pure (unknown : others, inner)
  p -> pure ([], p)

-- | What an unknown was found to be. One that nothing depends on can be
-- anything.
settle :: Found -> Set.Set Name -> Name -> Tactic Tm0
settle found needed unknown = case Map.lookup unknown found of
  Just value -> pure value
  Nothing
    | unknown `Set.member` needed -> failWith "cannot tell what a variable should be"
    | otherwise -> pure Nil

-- | Find the unknowns of each formula in turn among the facts, where the
-- formulas before it have not settled them.
search :: Goal -> Found -> [Fm0] -> Tactic Found
search goal = foldM $ \found wanted ->
  let partly = fill found wanted
   in if Set.null (unknowns partly)
        then pure found
        else case [f | (_, thm) <- goal.facts, Just f <- [match partly thm.concl found]] of
          f : _ -> pure f
          [] -> failWith "cannot tell what a variable should be, and no hypothesis settles it"

-- | Prove each formula: by a hypothesis if it is one, else as a new goal.
discharge :: Goal -> (Goal -> Tactic Thm) -> [Fm0] -> Tactic [Thm]
discharge goal next = traverse $ \wanted ->
  case find ((== wanted) . (.concl)) (map snd goal.facts) of
    Just thm -> pure thm
    Nothing -> next goal{target = wanted}

execute :: Context -> Goal -> Syntax.Tactic -> (Goal -> Tactic Thm) -> Tactic Thm
execute context goal tactic next = case tactic of
  Syntax.Intro names -> introduce names goal
  Syntax.Exact written -> do
    thm <- fact context goal written
    if thm.concl == goal.target
      then pure thm
      else failWith ("that proves something else:\n  " <> Pretty.render (Pretty.formula thm.concl))
  Syntax.Assumption -> case find ((== goal.target) . (.concl)) (map snd goal.facts) of
    Just thm -> pure thm
    Nothing -> failWith "the goal is not among the hypotheses"
  Syntax.Have name written script -> do
    wanted <- formula context goal written
    thm <- locally (run context goal{target = wanted} script)
    next (assumed name thm goal)
  Syntax.Note name written -> do
    thm <- fact context goal written
    next (assumed name thm goal)
  Syntax.Let name written -> do
    t <- term context goal written
    next (Goal goal.facts ((name, t) : goal.terms) goal.target)
  Syntax.Find written name -> do
    (wanted, open') <- elaborate Elaborate.shape context goal written
    case [(thm, found) | (_, thm) <- goal.facts, Just found <- [match wanted thm.concl mempty]] of
      (thm, found) : _ -> do
        let named = [(x, t) | x <- open', Just t <- [Map.lookup (unknownFor x) found]]
            known = maybe goal.facts (\n -> (n, thm) : goal.facts) name
        next (Goal known (named <> goal.terms) goal.target)
      [] -> failWith "no hypothesis has that shape"
  Syntax.Apply written -> do
    thm <- fact context goal written
    (unknown, body) <- open thm.concl
    let ways = [(premises, found) | (premises, conclusion) <- splits body, Just found <- [match conclusion goal.target mempty]]
    case ways of
      [] -> failWith "the goal is not what that would prove"
      (premises, found0) : _ -> do
        found <- search goal found0 premises
        values <- traverse (settle found (foldMap (unknowns . fill found) premises)) unknown
        general <- foldM (flip allE) thm values
        discharge goal next (map (fill found) premises) >>= foldM mp general
  Syntax.Exists written -> do
    witnesses <- traverse (term context goal) written
    let at p witness = case p of
          Ex _ body -> pure (instantiate witness body)
          _ -> failWith "more witnesses than the goal asks for"
    inner <- foldM at goal.target witnesses
    next goal{target = inner} >>= exI goal.target witnesses
  Syntax.Split -> case goal.target of
    And p q -> do
      left <- locally (next goal{target = p})
      right <- locally (next goal{target = q})
      conj [left, right]
    _ -> failWith "the goal is not a conjunction"
  Syntax.Left_ -> case goal.target of
    Or p q -> next goal{target = p} >>= \thm -> rule (OrI1 thm q)
    _ -> failWith "the goal is not a disjunction"
  Syntax.Right_ -> case goal.target of
    Or p q -> next goal{target = q} >>= rule . OrI2 p
    _ -> failWith "the goal is not a disjunction"
  Syntax.Exfalso -> next goal{target = Bot} >>= exFalso goal.target
  Syntax.Cases written naming -> do
    thm <- fact context goal written
    apart (stem written) naming thm goal next
  Syntax.Invert written rigid -> do
    thm <- fact context goal written
    existing <- namesInUse
    casesOf thm goal.target $ \c ->
      symex 0 rigid [] [] goal.target (c.equations <> c.premises) (atLeaf existing (stem written))
  Syntax.Symex written depth rigid opaque shut -> do
    thm <- fact context goal written
    existing <- namesInUse
    frozen <- traverse bodyOf opaque
    sealed <- traverse bodyOf shut
    symex depth rigid frozen sealed goal.target [thm] (atLeaf existing (stem written))
  Syntax.Constructor chosen written -> case goal.target of
    Atomic predicate args -> do
      given <- traverse (\(var, t) -> (unknownFor var,) <$> term context goal t) written
      let fits c = foldM (\found (wanted, actual) -> matchTerm wanted actual found) (Map.fromList given) (zip (map asUnknowns c.args) args)
      case [(c, found) | c <- clauses predicate, maybe True (== c.name) chosen, Just found <- [fits c]] of
        [] -> failWith "no such clause concludes the goal"
        (c, found0) : _ -> do
          let premises = map (subst (asUnknowns . Var)) c.premises
              valueOf found var = case Map.lookup (unknownFor var) found of
                Just value -> pure value
                Nothing -> failWith ("say what the clause's " <> var <> " is: with " <> var <> " := ..")
          found <- search goal found0 premises
          values <- traverse (valueOf found) c.vars
          discharge goal next (map (fill found) premises) >>= byClause predicate c.name values
    _ -> failWith "the goal is not a defined predicate"
  Syntax.Evaluate within -> knowingCalls goal $ \g -> do
    (k, env, code, conclude) <- evaluation g.target
    let known = map snd g.facts
        finish = conclude known (\wanted -> next g{target = wanted})
        byClauses = evaluateAtSomeDepth deepening known env code finish
        -- Nothing in it to reason about: it is run.
        whole = traverse (traverse (const Nothing)) [env, code]
        runClosed budget r c = rule (EvalRun budget r c) >>= finish
    case (k, whole) of
      -- A budget asked for is meant for the run, not for the clauses.
      (Var (Free m), Just [env', code'])
        | isUnknown m, Just budget <- within -> runClosed budget env' code'
        | isUnknown m -> runClosed 10000000 env' code' `orElse` byClauses
      (Var (Free m), _) | isUnknown m -> byClauses
      _ -> evaluate deepening known k env code >>= finish
  Syntax.EvaluateByCases shut -> knowingCalls goal $ \g -> do
    existing <- namesInUse
    sealed <- traverse bodyOf shut
    let toEvaluate target = (\(_, env, code, conclude) -> (env, code, conclude)) <$> evaluation target
    evaluateByCases deepening sealed toEvaluate g.target (map snd g.facts) (atLeafOf g next existing "branch")
  Syntax.Rewrite backwards written place -> do
    equation <- fact context goal written >>= if backwards then sym else pure
    case (place, equation.concl) of
      (Just name, _) -> case lookup name goal.facts of
        Just thm -> do
          rewritten <- rewrite equation thm
          let known = [(n, if n == name then rewritten else t) | (n, t) <- goal.facts]
          next (Goal known goal.terms goal.target)
        Nothing -> failWith ("no hypothesis " <> name)
      (Nothing, Equal s t) -> case occurrences s goal.target of
        Just motive -> do
          thm <- next goal{target = instantiate t motive}
          back <- sym equation
          rule (Subst motive back thm)
        Nothing -> failWith "the goal does not mention the left side of that equation"
      _ -> failWith "that is not an equation"
  Syntax.Induction x names -> do
    inUse <- Set.member x <$> namesInUse
    unless inUse (failWith (x <> " is not a variable here"))
    when (any (Set.member x . freeVars . (.concl) . snd) goal.facts) $
      failWith ("a hypothesis mentions " <> x <> "; induct before introducing it")
    let motive = abstract x goal.target
        at t = instantiate t motive
        atomic = instantiate (free x) notPair
        (chosen, hypotheses) = splitAt 2 names
    atomCase <- locally $ do
      isAtom <- assume atomic
      next (assumed (unusedName "atom" goal.facts) isAtom goal) >>= impI atomic >>= allI x
    pairCase <- locally $ do
      (l, r) <- case chosen of
        [l, r] -> claim l *> claim r *> pure (l, r)
        _ -> (,) <$> fresh x <*> fresh x
      forLeft <- assume (at (free l))
      forRight <- assume (at (free r))
      let withLeft = case hypotheses of
            name : _ -> (name, forLeft) : goal.facts
            [] -> (unusedName "ih" goal.facts, forLeft) : goal.facts
          withBoth = case hypotheses of
            [_, name] -> (name, forRight) : withLeft
            _ -> (unusedName "ih" withLeft, forRight) : withLeft
      next (Goal withBoth goal.terms (at (free l :. free r)))
        >>= impI (at (free r))
        >>= impI (at (free l))
        >>= allI r
        >>= allI l
    rule (Induct motive atomCase pairCase) >>= allE (free x)
  Syntax.ByCases left right name -> do
    l <- term context goal left
    r <- term context goal right
    decided <- rule (EqDec l r)
    orE decided (\yes -> next (assumed name yes goal)) (\no -> next (assumed name no goal))
  Syntax.Contradiction -> do
    let known = map snd goal.facts
        refuted thm = case thm.concl of
          Equal _ _ ->
            decompose thm >>= \case
              Refuted bot -> pure (Just bot)
              Equations _ -> pure Nothing
          Imp p Bot | Just proof <- find ((== p) . (.concl)) known -> Just <$> mp thm proof
          _ -> absurdity thm
    firstJust refuted known >>= \case
      Just bot -> exFalso goal.target bot
      Nothing -> failWith "no hypothesis is plainly absurd"
  Syntax.Reflexivity -> case goal.target of
    Equal s t | s == t -> refl s
    _ -> failWith "the goal is not an equation between identical trees"
  Syntax.Symmetry -> case goal.target of
    Equal s t -> next goal{target = Equal t s} >>= sym
    _ -> failWith "the goal is not an equation"
  where
    deepening = Deepening (proved "evaluation_goes_deeper") (proved "depths_meet")
    proved name = Map.lookup name context.theorems

    -- The depth, environment and code of the evaluation that a goal says
    -- there is, and the goal from an evaluation of them. The goal may go
    -- on to say more of the value: that is proved once the value is had,
    -- from what is known and with a way to have something proved.
    evaluation target = do
      (outer, body) <- openExists target
      let (running, more) = case body of
            And first rest -> (first, Just rest)
            _ -> (body, Nothing)
      (inner, evaluating) <- openExists running
      case evaluating of
        Eval k env code _
          | Set.null (foldMap unknownsOf [env, code]) ->
              pure . (k,env,code,) $ \known further thm -> case match evaluating thm.concl mempty of
                Nothing -> failWith ("it evaluates otherwise:\n  " <> Pretty.render (Pretty.formula thm.concl))
                Just found -> do
                  ran <- traverse (settle found mempty) inner >>= \ws -> exI (fill found running) ws thm
                  whole <- case more of
                    Nothing -> pure ran
                    Just said -> saidOf known further (fill found said) >>= \held -> conj [ran, held]
                  traverse (settle found mempty) outer >>= \ws -> exI target ws whole
        _ -> failWith "the goal is not an evaluation of given code in a given environment"

    -- What a goal says of a value: known already; or that it is of one
    -- of several forms, by the first that it is of, with what that form
    -- comes with; or as it stands.
    saidOf known further wanted = case find ((== wanted) . (.concl)) known of
      Just thm -> pure thm
      Nothing -> ofAForm known further wanted >>= maybe (heldOr known further wanted) pure

    -- Part by part: known already, or that a tree is of a form it is
    -- of, or else left to prove.
    heldOr known further wanted = case (find ((== wanted) . (.concl)) known, wanted) of
      (Just thm, _) -> pure thm
      (Nothing, And p q) -> do
        first <- heldOr known further p
        rest <- heldOr known further q
        rule (AndI first rest)
      (Nothing, _) -> ofAForm known further wanted >>= maybe (further wanted) pure

    ofAForm known further = \case
      Or p q ->
        ofAForm known further p >>= \case
          Just thm -> Just <$> rule (OrI1 thm q)
          Nothing -> ofAForm known further q >>= traverse (rule . OrI2 p)
      p -> do
        (xs, body) <- openExists p
        let (equation, with) = case body of
              And first rest -> (first, Just rest)
              _ -> (body, Nothing)
        case equation of
          Equal s t
            | Set.null (unknownsOf s)
            , Just found <- matchTerm t s mempty
            , all (`Map.member` found) xs -> do
                same <- refl s
                inner <- case with of
                  Nothing -> pure same
                  Just rest -> heldOr known further (fill found rest) >>= \held -> conj [same, held]
                Just <$> exI p (map (found Map.!) xs) inner
          _ -> pure Nothing

    -- The code that runs once a function has all its arguments.
    bodyOf name = case Map.lookup name context.globals of
      Just (Clo _ body) -> pure (embed (innermost body))
      _ -> failWith (name <> " is not a function defined here")
    innermost = \case
      CLam _ body -> innermost body
      CLet _ rest@(CLam _ _) -> innermost rest
      body -> body

    introduce names g = case (names, g.target) of
      ([], _) -> next g
      (x : more, All _ body) -> do
        claim x
        introduce more g{target = instantiate (free x) body} >>= allI x
      (h : more, Imp p q) -> do
        hypothesis <- assume p
        introduce more (assumed h hypothesis g){target = q} >>= impI p
      _ -> failWith "nothing more to introduce"

    -- What symbolic execution leaves becomes hypotheses. The hypotheses
    -- and names already there are brought in line with it, a variable of
    -- theirs that it replaced becomes a name for what replaced it, and a
    -- branch that the hypotheses now make absurd is closed.
    atLeaf = atLeafOf goal next

    atLeafOf g continue existing name leaf = do
      before <- traverse (traverse (adapt leaf)) g.facts
      firstJust absurdity (map snd before) >>= \case
        Just bot -> exFalso leaf.goal bot
        Nothing -> do
          let known = foldl (\facts thm -> (unusedName name facts, thm) : facts) before leaf.facts
              replaced =
                [ (x, adaptTerm leaf (free x))
                | thm <- leaf.learned
                , Equal (Var (Free x)) _ <- [thm.concl]
                , x `Set.member` existing
                ]
              named = replaced <> [(n, adaptTerm leaf t) | (n, t) <- g.terms]
          continue (Goal known named leaf.goal)

    -- What is known of a function's call as a whole, that for some
    -- arguments it returns a value, is first taken to what it says of
    -- the function's body: which is where evaluating other code that
    -- makes the call comes to.
    knowingCalls = opening []

    opening done g continue = firstJust unopened g.facts >>= \case
      Nothing -> continue g
      Just (name, whole, body) -> do
        existing <- namesInUse
        let open' returned =
              symex 16 [] [] [body] g.target [returned] $
                atLeafOf g (\g' -> opening (name : done) g' continue) existing name
        case whole.concl of
          Ex _ _ -> exE whole (const open')
          _ -> open' whole
      where
        -- At some depth, or at one that is a variable and so any.
        unopened (name, thm)
          | name `elem` done = pure Nothing
          | otherwise = case thm.concl of
              Ex _ at
                | Eval (Var (Free "$depth")) Nil code value <- instantiate (free "$depth") at
                , "$depth" `Set.notMember` foldMap termFreeVars [code, value] ->
                    call name thm code value
              Eval (Var (Free _)) Nil code value -> call name thm code value
              _ -> pure Nothing
        call name thm code value =
          calledBody code >>= \case
            Just (env, body)
              | not (any (isBody env body value . (.concl) . snd) g.facts) ->
                  pure (Just (name, thm, body))
            _ -> pure Nothing
        isBody env body value = \case
          Eval _ env' body' value' -> env' == env && body' == body && value' == value
          _ -> False

-- | What to call the facts that come of a fact: after its own name, less
-- any number that has.
stem :: Fact -> Name
stem = \case
  Known name | base <- Text.dropWhileEnd isDigit name, not (Text.null base) -> base
  _ -> "h"

-- | Take a fact apart as far as conjunctions, existentials and
-- disjunctions go, or as far as the naming says. An equation between
-- pairs comes apart into equations between their parts.
apart :: Name -> Maybe Naming -> Thm -> Goal -> (Goal -> Tactic Thm) -> Tactic Thm
apart fallback naming thm goal next = case (naming, thm.concl) of
  (Just (Whole name), _) -> next (assumed name thm goal)
  (Just (Parts [only]), _) -> apart fallback (Just only) thm goal next
  (_, And _ _) -> do
    left <- andE1 thm
    right <- andE2 thm
    let (forLeft, forRight) = case naming of
          Just (Parts (first : others)) -> (Just first, Just (Parts others))
          _ -> (Nothing, Nothing)
    apart fallback forLeft left goal (\goal' -> apart fallback forRight right goal' next)
  (_, Ex (Hint hint) _) -> do
    (x, forBody) <- case naming of
      Just (Parts (Whole chosen : others)) -> claim chosen *> pure (chosen, Just (Parts others))
      Just (Parts (_ : _)) -> failWith "name the variable of an existential before what it governs"
      _ -> (,Nothing) <$> fresh hint
    exEAs x thm (\_ body -> apart fallback forBody body goal next)
  (_, Or _ _) -> orE thm (\l -> apart fallback naming l goal next) (\r -> apart fallback naming r goal next)
  (_, Bot) -> exFalso goal.target thm
  (_, Equal (_ :. _) (_ :. _)) ->
    decompose thm >>= \case
      Refuted bot -> exFalso goal.target bot
      Equations parts ->
        let names = case naming of
              Just (Parts chosen) -> [name | Whole name <- chosen]
              _ -> []
            named sofar (part, name) = (maybe (unusedName fallback sofar) id name, part) : sofar
            known = foldl named goal.facts (zip parts (map Just names <> repeat Nothing))
         in next (Goal known goal.terms goal.target)
  _ -> next (assumed (unusedName fallback goal.facts) thm goal)

-- | The ways to read a formula as premises and a conclusion.
splits :: Fm0 -> [([Fm0], Fm0)]
splits p =
  ([], p) : case p of
    Imp premise rest -> [(premise : premises, conclusion) | (premises, conclusion) <- splits rest]
    _ -> []

unknownFor :: Name -> Name
unknownFor = ("?" <>)

-- | A clause's own variables, as unknowns.
asUnknowns :: Tm0 -> Tm0
asUnknowns t =
  t >>= \case
    Bound i -> absurdIdx i
    Free var -> free (unknownFor var)

unknownsOf :: Tm0 -> Set.Set Name
unknownsOf = Set.filter isUnknown . termFreeVars

firstJust :: (a -> Tactic (Maybe b)) -> [a] -> Tactic (Maybe b)
firstJust f = \case
  [] -> pure Nothing
  x : xs -> f x >>= maybe (firstJust f xs) (pure . Just)
