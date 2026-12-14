# Could one operation serve both reflection and ordinal induction?

[Language guide](../README.md) · [How PX does this today](SEMANTICS.md#crossing-a-level) · [Bootstrap design](BOOTSTRAP.md) · [Experiments](DIRECTIONS.md)

**Research question.** Suppose the next level can form a proposition expressing the result of a lower semantic judgment on arbitrary data. How much of the present soundness and induction development could we recover using just that operation, compositional logic and induction?

There are two reasons to try. In the soundness proof a program takes a formula containing a lower membership judgment and returns a proposition representing that judgment. In the ordinal proof a program takes an index and returns a proposition asserting that a jump at that index preserves progressiveness for every lower family. Both need to turn a statement about lower objects into something that another program can build and manipulate.

There is a substantial difference between *being able to write* `M₀(A,x,y)` in a theorem and *being able to compute a proposition code* for it as part of a larger formula. The first is already available in PX. The second has to keep working when `A,x,y` arrive at runtime, even when `A` is malformed.

## Three languages to compare

| Experiment | Resources | First result to reproduce |
| --- | --- | --- |
| A. Computation and deduction | Finite trees, code, equality, first-order logic, tree induction, bounded evaluation | Self-interpretation, checking proofs, the halting diagonal and the fixed point theorem |
| B. Represented propositions | A plus stratified satisfaction of formula codes, a way to refer to the preceding satisfaction predicate, and induction for the expanded language | Soundness of A, then the successor soundness construction and induction for represented families |
| C. Extensional mathematics | The current hierarchy of PERs, dependent functions, intersections, subsets, identities and universes | Equality of different implementations, singleton parametricity, the current reflection and Veblen results |

A has a concrete counterpart in the evaluation fragment. C is implemented. B is a proposed alternative. Compiling B into C would show that C can express the smaller interface. To show that B can stand on its own, give its rules an independent model and port the target proofs without invoking C implicitly.

## First experiment with a derived operation

Keep the current type system. At the boundary between levels expose just these laws, stated over **all** input trees.

```text
HoldsBelowₙ(C) is a proposition at n+1

Standsₙ₊₁(HoldsBelowₙ(C)) ↔
    Tₙ(C,C) ∧ ∃ w. Mₙ(C,w,w)
```

Keep the typehood conjunct until the library supplies the lemma that membership entails formation at the relevant level. At the first successor, use the [existing theorem for `holdsLow(f,a)`](../theories/Shared/Reflection/lifted.px) with a constant function returning `C`. For the general form, let the lower program be partial. The upper proposition still has to be formed on an input on which the lower program diverges. Its truth then requires evidence of a successful run. A constructor that evaluates `f a` eagerly before building the proposition would lose this property.

The following public operations could use that implementation internally.

```text
Reflectₙ(TypeEquals A B)      = Id (U n) A B
Reflectₙ(MemberEquals T x y)  = HoldsBelowₙ(Id T x y)
```

Prove formation, the two directions of truth, and compatibility with the environment used to evaluate argument terms. Use these laws at the two call sites, [`atomTypeAt`](../self/meaning.px) and the [higher jump proof](../theories/Shared/Ordinals/phihigh.px). The key check is whether the clients ever have to invert the representation to get stronger facts. Each such use reveals a missing law.

There are three different implementations of this interface worth distinguishing.

1. **Derived notation and lemmas.** Expand into existing trees. This can be tested without a logical change. The large underlying derivations still exist.
2. **A checked elaboration rule.** Admit shorter proof syntax and prove or check expansion to the old format. This can reduce the cost of carrying proofs around. Preserve an expansion for the previous checker.
3. **A new primitive type constructor.** Supply full type equality, member equality, formation, universe and lifting clauses. Prove they admit a model and investigate whether old-language proofs can be recovered. The two displayed truth laws alone underdetermine a PER constructor. In particular they do not specify which other values are related or how two distinct applications compare.

Even an extension with a sound model might prove new old-language sentences. Conservativity is a separate claim. And a new tag is observable to raw programs, so an expansion that preserves truth may still change code equality.

## Satisfaction without a general type universe

Use formula codes with explicit binders. Write `Satₙ(ρ,p)` for satisfaction of an `Lₙ` formula code `p` under an assignment `ρ`. For this experiment, `L₀` contains the tree and evaluation language, `L₁` adds access to `Sat₀`, and `Lₙ₊₁` adds access to `Satₙ`. Thus `Satₙ` is available **in the next language**. The subscripts here name the interpreted languages. In PX, `trueIn` already uses level-0 types to interpret the evaluation fragment.

Give syntax a structural scope check. Interpret malformed codes as false and specify when an assignment supplies all the required variables. The equations below assume well-formed inputs. `All p` contains the syntax of an open body. `Lift r t` contains terms computing an environment and a lower formula code.

```text
Satₙ(ρ, Equal s t)     ↔ val(ρ,s) = val(ρ,t)
Satₙ(ρ, Eval k r c v)  ↔ Eval(val(ρ,k), val(ρ,r), val(ρ,c), val(ρ,v))
Satₙ(ρ, Bot)           ↔ ⊥
Satₙ(ρ, And p q)       ↔ Satₙ(ρ,p) ∧ Satₙ(ρ,q)
Satₙ(ρ, Or p q)        ↔ Satₙ(ρ,p) ∨ Satₙ(ρ,q)
Satₙ(ρ, Imp p q)       ↔ (Satₙ(ρ,p) → Satₙ(ρ,q))
Satₙ(ρ, All p)         ↔ ∀ x. Satₙ(push(x,ρ),p)
Satₙ(ρ, Ex p)          ↔ ∃ x. Satₙ(push(x,ρ),p)
Satₙ₊₁(ρ, Lift r t)    ↔ Satₙ(val(ρ,r),val(ρ,t))
```

For closed formulas one can abbreviate `Satₙ([],p)` by `Holdsₙ(p)`. If earlier satisfaction atoms keep their original tags on inclusion, use the same last law for every strictly earlier index. Alternatively define the translation into iterated adjacent lifts and prove that translation correct. Silent renumbering of a lower truth predicate changes its intended meaning.

**Why this is a plausible seed.** A same-level recursive call goes to a smaller formula. A dynamic call can be made on an arbitrarily large computed formula only at a strictly lower level. For the external model, recurse first on the level and then on the formula. Quantification ranges over trees. Satisfaction is a logical relation, so computing the constructor `All` need never decide a universal proposition.

The [bootstrap chapter](BOOTSTRAP.md#a-chain-that-actually-gains-strength) describes how to use the equations for soundness. In particular, the induction schema must allow the new satisfaction predicates in motives. At each stage the checker of a proof can still operate entirely on syntax. Proving the truth of its output requires a theory capable of the relevant semantic induction.

### An example of adding just one semantic case

Let `p` encode the open formula `x = A`, and let `r` assign `B` to `x`. A program constructs `Lift (Const r) (Const p)`. This is good upper syntax. Its truth reduces to the lower satisfaction question, which reduces to `B = A`. The example is false and well formed.

Replace `p` by a runtime value supplied by a user program. Its truth now depends on whether the value is a well-scoped lower formula and what that formula says. The outer constructor stays simple. This is the function played today by the elaborate lower assertion encoding.

If the new language also allows `Sat₀` as an atom, a proof with modus ponens on formulas mentioning `Sat₀` can be outside the old proof fragment. Reuse the **argument** that modus ponens preserves any interpretation satisfying the implication law. Transport of a theorem about formulas containing only old atoms would not cover that mixed instance.

## The hard test is the family argument

Let a lower family be a program `f` such that for each tree `x`, it returns some well-formed closed `Lₙ` code. Express what the family says by

```text
P_f(x) ≡ ∃ p. applies(f,x,p) ∧ Satₙ([],p)
```

At the next level, for a fixed program order, we can write a formula describing progressiveness,

```text
Progressiveₙ(f) ≡
  ∀ x in the order. (∀ y below x. P_f(y)) → P_f(x)
```

and try to form a proposition for an index `a` asserting

```text
∀ f. Familyₙ(f) ∧ Progressiveₙ(f)
     → Familyₙ(Jₐ f) ∧ Progressiveₙ(Jₐ f)
```

This is the role of the assertions about all jumps in [`phiinduction`](../theories/Shared/Ordinals/phiinduction.px) and [`phihigher`](../theories/Shared/Ordinals/phihigher.px). Application to a computed argument can be expressed by quantifying over the output of an `Eval` relation, since computations are already first-order objects.

**There is a possible obstruction.** Expressing the last statement a level up is only half the job. The transformed family `Jₐ f` has to keep returning propositions **at the original level**. Compare these two situations.

* If the family is a single open formula `p(x)`, a program can often build “`p` holds below `b`” by embedding a renamed copy of `p` under a quantifier. The body is finite syntax and its truth proof uses substitution.
* If `f` is an arbitrary code producer, the body must run `f(y)` for an unknown `y` and use the truth of the resulting formula. The naive encoding calls `Satₙ` inside an `Lₙ` formula. A lift fixes the stratification but spends a level. Iterating the jump may spend one on every iteration.

The [actual Veblen jump](../theories/Shared/Ordinals/phijumps.px) is especially informative. It quantifies over **lists of smaller indices** and builds the corresponding iterated family with `jumpsAlong`. The length of this list is unknown when constructing the outer formula. Specializing a fixed finite sequence of jumps by hand does not cover that quantifier.

This gives a sharp experiment. First port the finite syntax version. Then attempt the arbitrary program version with the original level of the output fixed in the statement. A need for extra levels, or for evidence that generated families are well founded, would identify a real service provided by the type system. Failure of one translation would leave open whether another encoding could supply that service.

## Why arbitrary same-level code generation is dangerous

It is tempting to replace a syntactic binder by an arbitrary closure and assert, for every program `f`,

```text
Holds(All f) ↔ ∀ x. ∃ p. applies(f,x,p) ∧ Holds(p)
```

Assume implication and falsity give the usual negation law and that the equation applies without any formation check. A transformer can take a code `e` and return the constant function producing `Not (All e)`. The [operational fixed point theorem](../theories/Shared/Computability/recursion.px) supplies a program `e` whose behaviour is precisely that. No infinite tree is needed.

For `P = All e` the forward implication gives `Holds(Not P)` by choosing one argument and using determinism. Conversely, if `Holds(Not P)`, the fixed point supplies the required result on every argument. Thus `Holds(P) ↔ ¬Holds(P)`. Assuming the left side gives a contradiction, which proves its negation, and the reverse direction then gives another contradiction. This argument works intuitionistically.

The computational construction is available in PX. The **unrestricted semantic equation** belongs to the rejected proposal. Well-formedness of a dependent family in PX is a mathematical obligation. A program returning a tree with the right tag supplies no such evidence by itself.

| Alternative | What blocks the diagonal | Cost to examine |
| --- | --- | --- |
| Structural syntax and explicit environments | Same-level recursion goes to a literal subformula | Substitution proofs and closure under dynamically generated families |
| Strictly descending generated calls | Each computed proposition is interpreted lower down | Number of levels spent per jump |
| A formation or accessibility witness | Require evidence that all semantic dependencies have a well-founded order | Construction, transport and validation of witnesses |
| Partial or grounded satisfaction | Disquotation is available only on an established domain | Proving domain closure and specifying the logic of undefined inputs |
| Existing PER hierarchy | The model supplies a relation only with the needed type evidence | Induction-recursion, coherence and a large internal encoding |

## What would count as an answer?

Proving the checker sound in B would show that the full PER structure can be avoided for **that reflection theorem**. Reconstructing the jump at the same level would be a second, stronger result. Even both would leave open the full strength comparison, including type equality, functions on computable objects and proposition families outside the translation.

A longer-term experiment is to define a mathematical type in B by a code for a binary relation and proofs of symmetry and transitivity. Derive fixed-domain function spaces before attempting dependent families. The difficult step will be constructing a universe that classifies its own lower codes with coherent member relations. That is precisely the simultaneous formation and interpretation problem solved in [the Agda PER model](../agda/Shared/Semantics/Types.agda). Hiding that problem inside a new unrestricted satisfaction axiom would defeat the purpose of the comparison.
