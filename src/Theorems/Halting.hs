-- | No program decides which programs halt.
module Theorems.Halting
  ( halts
  , applies
  , decides
  , halting
  ) where

import DeBruijn (pattern I1, pattern IZ)

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Tactic
import Tactic.Eval
import Theorems.Divergence

-- | The code, run on its own, has a value.
halts :: Tm ctx -> Fm ctx
halts code = Ex "k" (Ex "v" (Eval (bound I1) Nil (weaken (weaken code)) (bound IZ)))

-- | The function applied to the argument gives the result.
applies :: Tm ctx -> Tm ctx -> Tm ctx -> Fm ctx
applies f a w =
  Ex "k" (Eval (bound IZ) Nil (CApp (CQuote (weaken f)) (CQuote (weaken a))) (weaken w))

-- | @h@ gives an answer for every piece of code, and whatever it answers
-- is @True@ exactly when the code halts.
decides :: Tm ctx -> Fm ctx
decides h =
  All "code" $
    And
      (Ex "w" answer)
      (All "w" (Imp answer (And (Imp isTrue (halts code)) (Imp (halts code) isTrue))))
  where
    answer = applies (weaken (weaken h)) code (bound IZ)
    code = bound I1
    isTrue = Equal (bound IZ) "True"

-- | With a function and then the decider in the environment: ask whether
-- the function applied to itself halts, and do the opposite.
contrary :: T v
contrary = CEq (CApp (CVar (Succ Zero)) selfApplication) (CQuote "True") omega (CQuote "Unit")
  where
    selfApplication = listOf [CQuote "App", quoted, quoted]
    quoted = listOf [CQuote "Quote", CVar Zero]
    listOf = foldr CPair (CQuote Nil)

-- | 'contrary' as a function, for a given decider.
diagonal :: T v -> T v
diagonal decider = Clo (decider :. Nil) contrary

-- | @∀h. ¬decides h@.
--
-- Apply the diagonal function to itself. If that halted, the decider
-- would say so, and the function would then loop. So it does not halt;
-- but then the decider answers something other than @True@, on which it
-- halts.
halting :: Tactic Thm
halting = do
  loops <- selfApplicationLoops
  claim "h"
  specification <- assume (decides h)
  atProgram <- allE program specification
  answers <- andE1 atProgram
  correct <- andE2 atProgram

  runs <- assume (halts program)
  let refute leaf = case [fact | fact <- evaluations leaf, runsCode applySelf fact] of
        loop : _ -> do
          Eval depth _ _ value <- pure loop.concl
          allE depth loops >>= allE value >>= (`mp` loop)
        [] -> do
          ([body], [differs], [isClosure]) <- pure (evaluations leaf, denials leaf, closures leaf)
          (answer, w) <- answerFrom isClosure body
          allE w correct >>= (`mp` answer) >>= andE2 >>= (`mp` runs) >>= mp differs
  neverRuns <-
    exEs 2 runs (\_ evaluation -> symex 2 ["h"] Bot [evaluation] refute)
      >>= impI (halts program)

  let haltsAnyway notTrue leaf = do
        ([body], [isClosure]) <- pure (evaluations leaf, closures leaf)
        Equal closure _ <- pure isClosure.concl
        Eval depth _ _ _ <- pure body.concl
        let program' = CApp (CQuote (diagonal closure)) (CQuote (diagonal closure))
        isDecider <- sym isClosure
        body' <- rewrite isDecider body
        evaluate [body', notTrue] (Succ (Succ depth)) Nil program'
          >>= exI (halts program') [Succ (Succ depth), "Unit"]
          >>= rewrite isClosure
  contradiction <- exE answers $ \w answer -> do
    whenTrue <- allE w correct >>= (`mp` answer) >>= andE1
    isTrueOrNot <- rule (EqDec w "True")
    orE
      isTrueOrNot
      (\isTrue -> mp whenTrue isTrue >>= mp neverRuns)
      ( \notTrue ->
          exE answer (\_ evaluation -> symex 1 ["h"] (halts program) [evaluation] (haltsAnyway notTrue))
            >>= mp neverRuns
      )
  impI (decides h) contradiction >>= allI "h"
  where
    h = free "h"
    program = CApp (CQuote (diagonal h)) (CQuote (diagonal h))

    -- The decider is a closure whose body ran on the program: so the
    -- decider applied to the program gives what that body gave.
    answerFrom isClosure body = do
      Equal closure@(Clo captured code) _ <- pure isClosure.concl
      Eval depth (argument :. _) _ w <- pure body.concl
      function <- evalBy "quote" [depth, Nil, closure] []
      input <- evalBy "quote" [depth, Nil, argument] []
      answer <-
        evalBy
          "app"
          [depth, Nil, CQuote closure, CQuote argument, captured, code, argument, w]
          [function, input, body]
          >>= rewrite isClosure
          >>= exI (applies h program w) [Succ depth]
      pure (answer, w)

runsCode :: Tm0 -> Thm -> Bool
runsCode code fact = case fact.concl of
  Eval _ _ code' _ -> code == code'
  _ -> False

denials, closures :: Leaf -> [Thm]
denials leaf = [fact | fact <- leaf.facts, Imp (Equal _ _) Bot <- [fact.concl]]
closures leaf = [fact | fact <- leaf.facts, Equal (Clo _ _) _ <- [fact.concl]]
