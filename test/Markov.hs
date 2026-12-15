module Markov (markovNil, citation) where

import DeBruijn (pattern I1, pattern IZ)

import Kernel.Formula
import Kernel.Tree

markovNil :: Fm0
markovNil = All "c" (Imp (Imp (Imp success Bot) Bot) success)
  where
    success :: Fm1
    success = Ex "k" (Eval (bound IZ) Nil (bound I1) Nil)

citation :: Tree
citation = list ["Cite", list ["MarkovNil"]]
