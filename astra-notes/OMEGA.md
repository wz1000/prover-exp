# Uniform translation at the numerical difference level ω

[Internal PX translation](PX-OMEGA.md) · [Agda entry point](../agda/Shared/Difference/Omega/Uniform.agda) · [For every numbering](../agda/Shared/Difference/Omega/Classes.agda) · [For PX programs](../agda/Shared/Difference/Omega/PX/Classes.agda) · [Worked computations](../agda/Shared/Difference/Omega/Examples.agda) · [Proof idea](DIFFERENCE.md#the-calculation-at-ω) · [Other rank presentations](PRESENTATIONS.md)

The input test may change its answer arbitrarily many times before settling. Its first finite rank can arrive arbitrarily late. The output is a single effective family of positive tests for all description bounds. The translation never asks for a settling time or a genuine short index.

The construction is proved for every numbering with the interface [Numbering](../agda/Shared/Difference/Omega/Numbering.agda). [General.uniform](../agda/Shared/Difference/Omega/General.agda) is the statement below for such a numbering, and [Classes](../agda/Shared/Difference/Omega/Classes.agda) turns it into the [answer at level ω](DIFFERENCE.md#the-question). The tree numbering described here is one instance. [PX programs](#px-programs-as-the-numbering) are another, with a universal program, and for them the reverse translation is itself a program.

## The executable statement

The stage function `batch p k s` returns a finite list of optional pairs $(r,F)$, where $r$ is a natural number and $F$ is a finite list of observations. Ignore the empty entries. The only inputs are an index-test code $p$, a complexity bound $k$ and a round $s$. The open at rank $r$ is

$$
V_{p,k,r}=\bigcup_{s,F\,:\,(r,F)\in\mathrm{batch}(p,k,s)}
              \bigcap_{u\in F} B_u.
$$

Repeated observations and repeated pairs are harmless. For $E=E_x$, [Uniform.Hit](../agda/Shared/Difference/Omega/Uniform.agda) expresses exactly that some emitted $F$ at the rank is contained in $E$. The Agda theorem `uniform` has the following type with implicit arguments suppressed.

```agda
∀ p k E t → Bounded k E →
  (∀ e → Names e E → Correct (Test p e) t) →
  Correct (Hit p k E) t
```

Here `Names e E` is equality of enumerated sets in both directions. `Bounded k E` is existence of one such program of size at most $k$. `Correct H t` says that every witnessed least rank of $H$ has parity $t$, and that absence of any hit implies $t=0$. These are the two cases of the ordinary $D_\omega$ definition. The witness of boundedness and the correct answer occur only in the proof. Applying the theorem at every point gives the forward implication for a property.

For the reverse implication, [CompileBack.compiled](../agda/Shared/Difference/Omega/CompileBack.agda) proves

```agda
∀ g E t → (∀ k → Bounded k E → Correct (Covers (opens g k) E) t) →
  ∀ e → Names e E → Correct (Test (specialize g e) e) t
```

Here $g$ is a single tree code presenting all the opens. `specialize g e` constructs a tree program for the supplied index by a finite expression in $g$ and $e$. Thus $(g,e,s)\mapsto\mathrm{report}(\mathrm{specialize}(g,e),e,s)$ is a uniform enumeration. The code is specialized per index. [Reverse.reverse](../agda/Shared/Difference/Omega/Reverse.agda) also accepts any effective stream of finite demands directly, including the output of the forward translator. An arbitrary Agda function of that type need not come with a program code. The code-level theorem fixes the input language explicitly.

## The numbering

[Programs](../agda/Shared/Difference/Omega/Programs.agda) uses a leaf and a binary pair. A program, an observation and a quoted value are all finite trees. Size counts internal nodes. A preorder bit encoding uses $2k+1$ bits for a tree of size $k$. For each bound, construct the short list by adjoining a leaf and pairing trees from the previous bound, retaining pairs within budget. `listed` and `locate` produce the exact position of any given short program. There is no unbounded alphabet and no validity filter.

The total evaluator runs one **stage**. Its operations include projection, composition, pairing, iteration over a unary natural and structural folding of a tree. A few computable operations on ranks and finite lists are primitive for convenience. The evaluator also has a diagonal enumeration of pairs of naturals. A program at stage $s$ gets its own literal tree paired with the unary numeral for $s$. Its result is read as a list of observations. The union of all stages is $W_e$. No stage has to decide whether a conventional unbounded computation will terminate.

An index-test code instead receives $(e,s)$ and reports one optional natural rank. An open-test code receives $(k,s)$ and reports one optional rank paired with finite demands. The same evaluator runs all three. A divergent search can simply produce no report at every stage.

### Relation to conventional descriptions

The machine and the checked theorems stand on their own. The following coding argument relates the machine to an ordinary acceptable numbering.

* Projections, composition and bounded iteration implement primitive recursion on unary naturals with a tuple of parameters. The base and step of `loop` receive the parameters, and the step additionally receives the counter and previous result. Successor pairs a leaf onto the numeral. Finite branching can use `branch`. Structural folding computes a numerical encoding of any tree by pairing the codes of its children and reserving zero for the leaf.
* Hence a program can simulate a fixed number of steps of an enumerating machine, reporting at most one newly observed item per step. Equivalently, use the stage as a proposed finite computation history and check it by primitive recursion. Every uniformly c.e. table can be presented in this form. Conversely the Agda evaluator is an explicit total algorithm, so its stage outputs can be dovetailed in a conventional numbering.
* To transport an input index test, compile each tree index into the external numbering before applying the external test. On the bounded side compile every external description up to the bound into a tree and take the maximum of their sizes, padding the empty list if necessary. Only preservation on valid names is needed. In reverse, the length of a compiled name supplies the required bound. No preservation of exact shortest lengths is assumed.
* For a general effective basis, enumerate the intersection represented by each emitted list using the effective finite-intersection operation. For the reverse direction singleton demands already represent any enumeration of basic opens. This also works for a noncomputable name of a computable point.

The effective-basis conversion is checked for any space with effective finite intersections ([Classes](../agda/Shared/Difference/Omega/Classes.agda)). The forward and reverse proofs use only the operations of [Numbering](../agda/Shared/Difference/Omega/Numbering.agda), so the transport to another programming system reduces to checking those operations for it. For a conventional numbering that is the universal function, the s-m-n theorem and the recursion theorem with parameters; it remains a paper argument. The tree instance requires no postulated universal interpreter, fixed-point equation, candidate-list oracle or correctness oracle for individual records.

## PX programs as the numbering

The tree language is total, so it has no program running all its programs, and the reverse translation gets one code per index rather than one per family. PX is partial and universal, and [PX/Numbering](../agda/Shared/Difference/Omega/PX/Numbering.agda) shows that its programs, under the evaluation relation transcribed from the kernel, satisfy the interface.

* **Codes and length.** A code is a PX closure whose atoms are among `Nil`, `Z`, `S`, `Var`, `Quote`, `Pair`, `Lam`, `App`, `Let`, `Split`, `Eq`, `Clo`, `True`, `False`; its length is its number of pairs. [Codes](../agda/Shared/Difference/Omega/PX/Codes.agda) lists all codes of each length. Over unbounded atom names no such list exists. Observations are arbitrary trees.
* **Stages.** Stage $s$ takes the $s$-th pair $(i,d)$ of the diagonal enumeration and runs the code on the numeral $i$ within $d$ nested applications. [Evaluator](../agda/Shared/Difference/Omega/PX/Evaluator.agda) gives that value exactly when the evaluation relation does. So a name enumerates exactly the members of the lists it returns for numerals, and a test reports $q$ for $e$ exactly when it returns the numeral $q$ for $[e,i]$ for some $i$ (`enumerates`, `tests`), the notions of the [PX theorems](PX-OMEGA.md).
* **A universal program.** [Interpreter](../agda/Shared/Difference/Omega/PX/Interpreter.agda) is a PX program that, given a depth, an environment and code, returns what Evaluator gives. Its proof follows the evaluator clause by clause; the programs are written with named variables and compiled to indices.
* **The fixed point.** [Fixed](../agda/Shared/Difference/Omega/PX/Fixed.agda) is Kleene's construction: a builder applied to itself gives the program, which at the numeral $n$ rebuilds its own code, runs the test on that code for every stage below $n$ through the interpreter, keeps the least rank, and returns everything the source that rank selects enumerates at stages below $n$. [Stages](../agda/Shared/Difference/Omega/PX/Stages.agda) gives the PX programs for unpairing, stages, histories, reports, ranks and selection with their correctness.
* **The reverse translation as a program.** [Effective](../agda/Shared/Difference/Omega/Effective.agda) asks of a numbering a family of opens for each code and a code for the test read off that family. In [Backward](../agda/Shared/Difference/Omega/PX/Backward.agda) a family is a PX program $u$ returning basis indices for $[k,q,i]$. The test for $u$ is a PX program: on $[e,n]$ it reads $n$ as a rank, an input, a depth and a stage, runs $u$ through the interpreter on the size of $e$, and returns the rank when $e$ enumerates the resulting index by that stage. A PX program computes it from $u$. It reports exactly the ranks of the test read off the family.
* **The forward translation as a program.** [Forward](../agda/Shared/Difference/Omega/PX/Forward.agda) gives the family of a test $p$ as a PX program, computed from $p$ by a PX program, for a given PX program $m$ that computes finite intersections of basic opens. On $[k,q,i]$ it reads off $i$ a position among the codes of length at most $k$, an $n\times n$ table of ranks and stages, and an index $j$. The codes are listed in the order of `upto k` ([Search](../agda/Shared/Difference/Omega/PX/Search.agda)), the table is decoded so that every table is read off some numeral ([Grid](../agda/Shared/Difference/Omega/PX/Grid.agda)), the conjunction of the record check of [Cells](../agda/Shared/Difference/Omega/PX/Cells.agda) runs over all cells, and the score $2\sum(r_{ij}+1)+b$ is computed from the table and proved to be the score of the ω block ([Score](../agda/Shared/Difference/Omega/PX/Score.agda)). When all cells are records and the score is $q$, the family runs $m$ on the union of the cells' observations and on $j$. [Coverage](../agda/Shared/Difference/Omega/PX/Coverage.agda) proves that a point lies in its open of rank $q$ at bound $k$ exactly when [Enumerate](../agda/Shared/Difference/Omega/Enumerate.agda) emits at bound $k$ an event of rank $q$ whose demands the point meets. The comparison is by covered points, since the events are finite lists of demands and the family gives basis indices; the classes see nothing else.

With these, [PX/Classes](../agda/Shared/Difference/Omega/PX/Classes.agda) proves on any effective space, with excluded middle as a hypothesis, that the Markov class is contained in the K class and that every K class whose family is a PX program is a Markov class; `classes₂` states the same in the two-case form with no classical step. On a space whose finite intersections a PX program computes, `Intersections.translations` and `equal₂` prove with no classical step that the Markov classes are exactly the K classes whose family is a PX program, each code computed from the other by a fixed PX program, and `BoundedMachines.transferred` carries the equality to machines with suitable translations in both directions. [Complexity](../agda/Shared/Difference/Omega/PX/Complexity.agda) relates the length of names to Kolmogorov complexity with PX as the machine, in both directions up to an additive constant, the second for points in some basic open, and [Names](../agda/Shared/Difference/Omega/PX/Names.agda) carries Markov tests between enumerations and programs computing Type-2 names (the paper's ν) through the same two programs.

## Pairs and bits

[Transfer](../agda/Shared/Difference/Omega/PX/Transfer.agda) compares program numberings. The translations of programs in both directions must preserve runs and be computable by the machine that receives a translated program as data. For a K test, the extra task is to turn a bound on the old description size into a sufficient bound on the translated size. The two numbers can be in different units.

**Why a constant additive overhead can fail.** [AlphabetCost](../agda/Shared/Difference/Omega/PX/AlphabetCost.agda) uses only four possible labels in each position of a list of length $n$. For each word $w$, the closure `Clo Nil (Quote w)` has $n+5$ pairs and returns $w$ on input `Nil`. Another short closure returns the atom `Z`, different even from the empty word. A deterministic target must distinguish these $4^n+1$ answers.

Suppose translated programs needed at most $k=c+5+n$ bits. Padding each string with one marker and then zeros injects them into $2^{k+1}$ positions. Take $n=c+6$. Then $k+1=2n$, so there are only $4^n$ positions. The theorem `binary-length` rules out the original `Acceptable` hypothesis for any machine with such an injective bit representation. The additive comparisons between two kinds of PX names measured in the same units are unaffected.

**What suffices.** `BoundedTranslation` asks for one conversion of bounds in each direction. A `Scale` supplies a bound $b(k)$ and a way to change a family program so that on $[k,q,i]$ it answers exactly as the old program on $[b(k),q,i]$. The lemma `computed-scale` constructs this from any PX program computing $b$. This is enough to repeat the argument on short descriptions at the converted bound. The two functions need not be inverses. The original `Acceptable` result follows by taking $b(k)=c+k$.

[BitLength](../agda/Shared/Difference/Omega/PX/BitLength.agda) proves the difference on a concrete instance. Serialize a pair with a one and the serializations of both children. Serialize a leaf with a zero and the four-bit position of its label in the fixed fourteen-symbol alphabet. The proof shows that the encoded tree and the unused suffix are uniquely determined. It verifies the exact length $6n+5$ for $n$ pairs. A PX program computes this bound. In reverse the number of bits already bounds the number of pairs. `no-additive` rules out the old hypothesis, while `bounded` and `BinaryClasses.transferred` give the general transfer and the class equality under the same intersection hypothesis.

This instance uses PX with its own execution relation and a new length. Translations to and from a separate universal machine and their size bounds still need to be supplied. These are safe Agda proofs about the fourteen-symbol numbering. The [Haskell checker](ATOMS.md#representation-and-cost) accepts arbitrary names.

## How the proof fits together

| Module | Checked step |
| --- | --- |
| [Numbering](../agda/Shared/Difference/Omega/Numbering.agda) | The interface. Enumeration and index tests by stages, a length with a finite list of short codes, and a fixed point for the switching procedure. |
| [Machine](../agda/Shared/Difference/Omega/Machine.agda), [Trees](../agda/Shared/Difference/Omega/Trees.agda) | `tracker` compiles the least reported rank through the previous stage. `collect` compiles every output of a specified candidate through that same prefix. `copy` branches on the tracker. Its own input supplies its index, while the selected candidate gets its own index. This is the fixed point the interface asks for. |
| [Traces](../agda/Shared/Difference/Omega/Traces.agda) | Every simulated rank below the default is a real report. A report at stage $s$ bounds all minima from $s+1$ onwards. No validity assumption enters this fact. |
| [Correctness](../agda/Shared/Difference/Omega/Correctness.agda) | The selected candidates and the enumerated set of the fixed point agree in both directions. This discharges the operational hypotheses of [Translation](../agda/Shared/Difference/Translation.agda). |
| [Arrays](../agda/Shared/Difference/Omega/Arrays.agda), [Tables](../agda/Shared/Difference/Omega/Tables.agda) | Every finite matrix of stage and rank choices has a tree code. Decoding agrees pointwise. The ordinal sum and binary vote respect that agreement without assuming function extensionality. |
| [Tickets](../agda/Shared/Difference/Omega/Tickets.agda) | A decision procedure validates the chosen drops. Flattening all lists from stages strictly before each drop gives exactly its required observations. |
| [Enumerate](../agda/Shared/Difference/Omega/Enumerate.agda), [Forward](../agda/Shared/Difference/Omega/Forward.agda) | A single trial either fails or produces an event. Every event is justified by a valid ticket and every valid ticket has an emitting trial with the same rank and observations. |
| [General](../agda/Shared/Difference/Omega/General.agda), [Uniform](../agda/Shared/Difference/Omega/Uniform.agda) | Running the trials on every certificate tree of size at most $s$ gives finite rounds. Any emitting trial is reached by the round equal to its own size. `Uniform` is the tree instance. |
| [Reverse](../agda/Shared/Difference/Omega/Reverse.agda), [CompileBack](../agda/Shared/Difference/Omega/CompileBack.agda) | Every finite subset of an enumerated set has a common witnessing stage. The generated program tries all pairs of open and name stages and reports exactly the corresponding hits, rank by rank. |
| [Levels](../agda/Shared/Difference/Omega/Levels.agda), [Classes](../agda/Shared/Difference/Omega/Classes.agda), [Scott](../agda/Shared/Difference/Omega/Scott.agda) | Hoyrup's definition of $D_\omega$ gives the two cases of `Correct`, and conversely with excluded middle. Demands and basic opens convert through effective finite intersections. The two classes of points and the translations between them. An instance with sets of trees. |
| [Effective](../agda/Shared/Difference/Omega/Effective.agda), [PX](../agda/Shared/Difference/Omega/PX/) | Families given by codes and the reverse test as a code. PX programs as a numbering with a universal interpreter and a fixed point that is a PX program, and both translations as PX programs: the forward family covers what Enumerate emits, so the Markov classes are the K classes of PX families. |

The general score uses $2\sum_{ij}(r_{ij}+1)+b$. At bound zero the only candidate is the identity tree. An index test that immediately reports rank 1 yields a one-cell certificate at stage 1 with empty demands and score 5. With the same certificate a silent test yields no event. [Examples](../agda/Shared/Difference/Omega/Examples.agda) checks these computations, source switching and the first two relevant stages of a reverse translation by definitional equality.

Enumerating all trees and tables is expensive. The construction establishes uniform effectiveness, with no useful complexity estimate. It never computes the final answer of an arbitrary difference test.
