-- | Prove the two directions of Tarski's clauses for a given unary formula.
module Tactic.Disquote (disquote) where

import Control.Monad (foldM, unless)
import Data.List (uncons)

import Encode qualified
import Kernel.Formula
import Kernel.Thm (Rule (..), Thm)
import Kernel.Tree
import Tactic hiding (claim)

-- | The goal is ∃p. shaped(p) ∧ ∀x. (trueHigh([x],Nil,p) → P(x)) ∧
-- (P(x) → trueHigh([x],Nil,p)). ExI checks the entire instance.
disquote :: (Name -> Maybe Thm) -> Fm0 -> Tactic Thm
disquote lookupFact goal = case goal of
  Ex _ body
    | And _ (All (Hint hint) (And _ (Imp p _))) <- instantiate Nil body -> do
        unless (null (freeVars p)) $ failWith "disquote needs a closed unary predicate"
        x <- fresh hint
        result <- prove [free x] p >>= allI x
        using result $ \fact -> do
          shape <- allE Nil fact >>= andE1
          both <- allE (free x) fact >>= andE2 >>= allI x
          conj [shape, both] >>= exI goal [code p]
  _ -> failWith "expected a code, its shape and both directions of truth at each argument"
  where
    lemma name args facts = do
      th <- maybe (failWith ("import Truth/disquote for " <> name)) pure (lookupFact name)
      foldM (flip allE) th args >>= flip (foldM mp) facts

    code :: Fm ctx -> Tm0
    code = embed . Encode.formula

    -- Keep each subproof once, even where both directions are needed.
    using th use = do
      body <- assuming th.concl use
      mp body th

    assuming p use = assume p >>= use >>= impI p

    lookupIndex env n = case uncons env of
      Nothing -> failWith "unbound index in disquote"
      Just (x, xs)
        | n == 0 -> (x,) <$> lemma "reading_the_first_variable" [x, list xs] []
        | otherwise -> do
            (y, earlier) <- lookupIndex xs (n - 1)
            (y,) <$> lemma "reading_a_later_variable" [numeral (n - 1), list xs, x, y] [earlier]

    value env t = case t of
      "Const" :. v :. Nil -> (v,) <$> lemma "reading_a_constant" [bs, v] []
      "Bound" :. i :. Nil | Just n <- unNumeral i -> do
        (v, seen) <- lookupIndex env n
        (v,) <$> lemma "reading_a_bound_term" [i, bs, v] [seen]
      "Pair" :. l :. r :. Nil -> do
        (x, left) <- value env l
        (y, right) <- value env r
        (x :. y,) <$> lemma "reading_a_pair" [bs, l, r, x, y] [left, right]
      _ -> failWith "expected a bound term in disquote"
      where
        bs = list env

    values env [] = ([],) <$> lemma "reading_no_terms" [list env] []
    values env (t : ts) = do
      (x, first) <- value env t
      (xs, rest) <- values env ts
      (x : xs,) <$> lemma "reading_more_terms" [list env, t, list ts, x, list xs] [first, rest]

    -- Each step proves shape and the two implications in the current environment.
    prove :: [Tm0] -> Fm ctx -> Tactic Thm
    prove env fm = case fm of
      Bot -> lemma "disquoting_falsehood" [bs] []
      Equal s t -> do
        let a = embed (Encode.term s)
            b = embed (Encode.term t)
        (x, first) <- value env a
        (y, second) <- value env b
        lemma "disquoting_an_equation" [bs, a, b, x, y] [first, second]
      Atomic predName terms -> do
        name <- case predName of
          Evaluates -> pure "disquoting_an_evaluation"
          SameType 0 -> pure "disquoting_type_equality"
          SameMember 0 -> pure "disquoting_member_equality"
          _ -> failWith "disquote only interprets level-zero predicates"
        let ts = map (embed . Encode.term) terms
        (xs, evaluated) <- values env ts
        lemma name (bs : ts <> xs) [evaluated]
      And a b -> binary a b And "shaping_a_conjunction"
        "a_true_conjunction_has_both_at_level_one" $ \call fromA fromB toA toB -> do
          let takeBoth claim = using claim $ \parts -> do
                left <- andE1 parts >>= mp fromA
                right <- andE2 parts >>= mp fromB
                conj [left, right]
              makeBoth parts = do
                left <- andE1 parts >>= mp toA
                right <- andE2 parts >>= mp toB
                call "both_true_make_a_true_conjunction_at_level_one" [left, right]
          pure (takeBoth, makeBoth)
      Or a b -> binary a b Or "shaping_a_disjunction"
        "a_true_disjunction_has_one_at_level_one" $ \call fromA fromB toA toB -> do
          Imp _ p <- pure fromA.concl
          Imp _ q <- pure fromB.concl
          let takeOne claim = orE claim
                (\l -> mp fromA l >>= \p' -> rule (OrI1 p' q))
                (\r -> mp fromB r >>= rule . OrI2 p)
              makeOne claim = orE claim
                (\l -> mp toA l >>= \t -> call "the_first_true_makes_a_true_disjunction_at_level_one" [t])
                (\r -> mp toB r >>= \t -> call "the_second_true_makes_a_true_disjunction_at_level_one" [t])
          pure (takeOne, makeOne)
      Imp a b -> binary a b Imp "shaping_an_implication"
        "a_true_implication_passes_on_at_level_one" $ \call fromA fromB toA toB -> do
          Imp t p <- pure fromA.concl
          let forward f = assuming p $ \x -> mp toA x >>= mp f >>= mp fromB
              backward f = do
                passes <- assuming t $ \x -> mp fromA x >>= mp f >>= mp toB
                call "what_passes_on_is_a_true_implication_at_level_one" [passes]
          pure (forward, backward)
      All h a -> binder h a All "shaping_a_universal"
        "a_true_universal_is_true_of_each_at_level_one"
        "what_is_true_of_each_is_a_true_universal_at_level_one"
      Ex h a -> binder h a Ex "shaping_an_existential"
        "a_true_existential_is_true_of_one_at_level_one"
        "what_is_true_of_one_is_a_true_existential_at_level_one"
      where
        bs = list env

        binary a b connective shapeName forwardName directions = locally $ do
          left <- prove env a
          right <- prove env b
          using left $ \l -> using right $ \r -> do
            [sa, fromA, toA] <- conjuncts 3 l
            [sb, fromB, toB] <- conjuncts 3 r
            Imp _ p <- pure fromA.concl
            Imp _ q <- pure fromB.concl
            let args = [code a, code b]
                call name more = lemma name (bs : Nil : args) (sa : sb : more)
            shape <- lemma shapeName args [sa, sb]
            step <- call forwardName []
            Imp t _ <- pure step.concl
            (takeApart, putTogether) <- directions call fromA fromB toA toB
            forth <- assuming t $ \claim -> mp step claim >>= takeApart
            back <- assuming (connective p q) putTogether
            conj [shape, forth, back]

        binder h@(Hint hint) a quantifier shapeName forwardName backName = locally $ do
          x <- fresh hint
          let v = free x
              args = [bs, Nil, code a]
          child <- prove (v : env) a >>= allI x
          using child $ \each -> do
            sa <- allE Nil each >>= andE1
            [fromA, toA] <- allE v each >>= andE2 >>= conjuncts 2
            Imp _ p <- pure fromA.concl
            let target = quantifier h (abstract x p)
            shape <- lemma shapeName [code a] [sa]
            step <- lemma forwardName args [sa]
            Imp t _ <- pure step.concl
            forth <- assuming t $ \claim -> do
              inner <- mp step claim
              case target of
                All {} -> allE v inner >>= mp fromA >>= allI x
                _ -> exEAs x inner $ \w one -> mp fromA one >>= exI target [w]
            back <- assuming target $ \claim -> case target of
              All {} -> do
                allTrue <- allE v claim >>= mp toA >>= allI x
                lemma backName args [sa, allTrue]
              _ -> exEAs x claim $ \w one -> do
                true <- mp toA one
                lemma backName (args <> [w]) [sa, true]
            conj [shape, forth, back]
