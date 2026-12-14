# Uniform translation at the numerical difference level ω

[Internal PX translation](PX-OMEGA.md) · [Agda entry point](../agda/Shared/Difference/Omega/Uniform.agda) · [For every numbering](../agda/Shared/Difference/Omega/Classes.agda) · [Worked computations](../agda/Shared/Difference/Omega/Examples.agda) · [Proof idea](DIFFERENCE.md#the-calculation-at-ω) · [Other rank presentations](PRESENTATIONS.md)

The input test may change its answer arbitrarily many times before settling. Its first finite rank can arrive arbitrarily late. The output is a single effective family of positive tests for all description bounds. The translation never asks for a settling time or a genuine short index.

The construction is proved for every numbering with the interface [Numbering](../agda/Shared/Difference/Omega/Numbering.agda). [General.uniform](../agda/Shared/Difference/Omega/General.agda) is the statement below for such a numbering, and [Classes](../agda/Shared/Difference/Omega/Classes.agda) turns it into the [answer at level ω](DIFFERENCE.md#the-question). The tree numbering described here is one instance.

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

The general score uses $2\sum_{ij}(r_{ij}+1)+b$. At bound zero the only candidate is the identity tree. An index test that immediately reports rank 1 yields a one-cell certificate at stage 1 with empty demands and score 5. With the same certificate a silent test yields no event. [Examples](../agda/Shared/Difference/Omega/Examples.agda) checks these computations, source switching and the first two relevant stages of a reverse translation by definitional equality.

Enumerating all trees and tables is expensive. The construction establishes uniform effectiveness, with no useful complexity estimate. It never computes the final answer of an arbitrary difference test.
