# Two blocks of the difference hierarchy inside PX

[Catalogue](RESULTS.md) · [One block in PX](PX-OMEGA.md) · [The general argument](DIFFERENCE.md) · [Rank presentations](PRESENTATIONS.md)

At $D_{\omega\cdot2}$ a test can report a finite rank $n$ or an upper rank $\omega+n$. **One finite report outranks every upper report**, even if the finite one comes much later. Both blocks use the parity of $n$. The answer for complete silence is `Even`.

PX proves [uniform forward translation](../theories/Shared/Difference/Blocks/forward.px) and [uniform reverse translation](../theories/Shared/Difference/Blocks/backward.px) as closed theorems in base logic. Each theorem names an executable PX compiler and asserts that applying it succeeds. They share the model of [partial names, atom stocks, bounds and tickets](PX-OMEGA.md#what-the-compilers-take-and-return) used at numerical $\omega$.

## The quantifiers matter

The [two-block interface](../theories/Shared/Difference/Blocks/priority.px) uses two arbitrary partial reporters. On input `[e,i]`, `p` can report $n$, and `q` can report $\omega+n$ by returning $n$. A returned numeral counts for numerical $i$. At a point $d$, index correctness requires the answer on **every** enumeration $e$ of that point. For any witnessed least finite report its parity must be the answer. Under the assumption of no finite report, the same holds for the upper block, with the default if that too is silent.

A family takes an atom stock and a height bound. For every such slice containing a description of the point, it must return two programs on tickets. Each ticket can offer a numerical rank in its block together with a finite list of positive observations. A ticket counts when all those observations belong to the point. The answer rule is the same as for reports.

```text
∀ p q. ∃ f. applies(twoForward, p :: q, f) ∧
  ∀ d t. bit(t) → twoIndex(p,q,d,t) → twoFamily(f,d,t)

∀ f. ∃ p q. applies(twoBackward, f, p :: q) ∧
  ∀ d t. twoFamily(f,d,t) → twoIndex(p,q,d,t)
```

The compiler gets neither the point nor the answer. Correctness is pointwise, so the same output works simultaneously at every point where the input is correct. These implications preserve classification. Times, ranks and tickets may change.

## What fails with a single cost

At $\omega$ the gate pairs two tickets and adds their costs. Its central property is that a cheaper replacement on **either** side strictly lowers the sum. Consequently both sides of a minimal pair must be minimal. This uses no search for a minimum.

[The obstruction](../theories/Shared/Difference/Costs/obstruction.px) proves in PX that no total binary PX operation on $\omega+\omega$ can be strictly increasing in each argument. Even associativity, commutativity and a prescribed zero are unnecessary.

1. Fix a finite $j$. All of $F(0,j),F(1,j),\ldots$ must lie below $F(\omega,j)$. A strictly increasing sequence of natural numbers reaches at least its index. Hence $F(\omega,j)$ must be in the upper block.
2. Now $F(\omega,0),F(\omega,1),\ldots$ is a strictly increasing sequence within that block. It would have to lie below $F(\omega,\omega)$. Subtracting the common block offset leaves the same impossible finite bound.

The same argument works externally for arbitrary mathematical functions. It rules out that particular method of combining costs. The compiler below still stays at the required level.

The [parametric gate](../theories/Shared/Difference/Costs/gate.px) takes executable programs for recognizing valid costs and combining them. Its [minimality theorem](../theories/Shared/Difference/Costs/algebra.px) takes the strict comparison as a parameter. It needs closure with termination on valid inputs and strict improvement in each coordinate. The [numerical instance](../theories/Shared/Difference/voting.px) is used by both compilers. A second [instance below $\omega^2$](../theories/Shared/Difference/Costs/pairs.px) uses the natural sum

$$
(\omega i+m)\mathbin{\#}(\omega j+n)=\omega(i+j)+(m+n).
$$

[Scoring](../theories/Shared/Difference/Costs/ordinal.px) leaves the leading coefficient alone and doubles the finite tail before adding the vote. A smaller cost beats either vote. These are verified operations and gate laws. A complete forward compiler at $\omega^2$ would also need traces, switching and a proof of their interaction with this order.

### Exactly when one cost suffices for a product

**External argument.** For a nonzero ordinal $\alpha$, a function $F:\alpha\times\alpha\to\alpha$ strictly increasing in each argument exists exactly when $\alpha=\omega^\gamma$ for some ordinal $\gamma$. These are the additively indecomposable ordinals. The claim concerns the cost operation alone. A singleton satisfies it vacuously and still needs a separate rule for voting.

Fix $a,b<\alpha$. List the values $F(x,0)$ for $x<a$ in order, followed by $F(a,y)$ for $y<b$ in order. This embeds the ordinal sum $a+b$ strictly below $F(a,b)$. Thus

$$
a+b\le F(a,b)<\alpha.
$$

If the Cantor normal form of $\alpha$ has at least two terms after expanding coefficients, take $a$ to be its first term and $b$ the remaining sum. Both are smaller than $\alpha$ and $a+b=\alpha$, a contradiction.

Conversely, below $\omega^\gamma$ natural sum merges the two finite lists of exponents, all still below $\gamma$. Increasing one operand increases the coefficient at the highest exponent where it changed, with no change above it. Adding the other operand preserves that comparison. This proves closure and strictness.

The general argument is about order types. Computing the operation requires an effective presentation with enough structure. The [presentation problem](PRESENTATIONS.md) already arises at $\omega$. The checked PX obstruction above handles the particular two-block case.

## How two local costs suffice

The proof uses two ordinary [trackers](../theories/Shared/Difference/tracker.px) and one [projection](../theories/Shared/Difference/Blocks/clip.px). Each tracker computes the minimum seen in a finite simulation. The projection gives the upper layer a numerical cost that can drop to zero.

| Stage on the machine's own index | Lower reading | Upper reading | Source copied |
| --- | --- | --- | --- |
| Neither tracker has a report | Default | Default | $a$ |
| Only the upper has a report, with minimum $n$ | Default | parity of $n$, cost $n+1$ | $i$ if even, $j$ if odd |
| Lower has minimum $m$ | parity of $m$, cost $m$ | Even, cost $0$ | $k$ if even, $l$ if odd |

The zero in the upper layer is a marker for entry into the lower block. Its even vote is harmless only because there is a separate proof about lower tickets. [Descent](../theories/Shared/Difference/Blocks/descent.px) proves the projected trace counts down. [Stability](../theories/Shared/Difference/Blocks/stable.px) requires a correct answer only for a stable finite lower reading, a stable **positive** upper reading, or the stable default.

[The five-source program](../theories/Shared/Difference/Blocks/machine.px) computes its own index and copies finite observations from the chosen source. Both ticket programs for a strategy refer to this **same** machine and its history. The demands at a stage include everything emitted strictly before it. [Records](../theories/Shared/Difference/Blocks/records.px) proves that a compatible lower record supplies an upper record of cost zero and conversely. Using independent copying machines could break this argument because the required observations could differ.

[One strategy](../theories/Shared/Difference/Blocks/strategy.px) gives the ordinary lower voting rules. The upper odd rule has an escape clause. If $i$ is the correct bounded witness and the answer is odd, a least upper ticket votes odd **or** there is a lower hit. The upper even rule uses $j$. When $a$ is the witness at an odd point, it is contradictory for the upper test to be silent.

* [Inner gates](../theories/Shared/Difference/Blocks/inner.px) and the [lower table](../theories/Shared/Difference/Blocks/bottom.px) range over $k,l$. They combine lower votes by AND over $l$ and OR over $k$. Upper votes use OR in both directions. If neither input gives the required odd vote, both supply lower hits and their tickets can be paired. This propagates the escape clause through every completion.
* [Outer gates](../theories/Shared/Difference/Blocks/outer.px) range over $i,j$. Here each lower table already has the correct least vote, so its tickets can be combined by [union](../theories/Shared/Difference/Blocks/choice.px). Silence of this union rules out the escape clause for every table. The ordinary AND over $j$ and OR over $i$ now work for upper votes.
* [Initial choices](../theories/Shared/Difference/Blocks/initial.px) take a union over $a$ in both layers. If both are silent, a correct initial candidate excludes an odd answer. [Compilation](../theories/Shared/Difference/Blocks/compiled.px) scores each layer separately using $2n+b$.

The construction never branches on eventual silence. Silence is an assumption in a proof of correctness. The programs use only finite observations. With $N$ candidates the direct forward construction considers $N^5$ source choices before accounting for the cost of observations or of constructing the candidate list.

The [reverse direction](../theories/Shared/Difference/Blocks/backward.px) separates the two outputs of the family and applies the original rank search to each. A program supplies a valid description bound for itself. On that slice the search reports exactly the covered ranks in each block. In particular, absence of lower reports implies absence of lower open hits.

## Changing the rank presentation

The [general interface](../theories/Shared/Difference/Presentation/interface.px) takes numerical codes, a comparison program, a colouring program and a default. [Uniform reverse translation](../theories/Shared/Difference/Presentation/reverse.px) works independently of all four choices. Its proof only transports individual hits and absence of hits. It does not use linearity, decidability of comparison or well-foundedness. Giving the resulting formulas their ordinary ordinal interpretation still requires an appropriate order.

For the [forward direction](../theories/Shared/Difference/Presentation/forward.px), the caller supplies [coordinates](../theories/Shared/Difference/Presentation/coordinates.px) for two blocks. The decoder must read every numerical code as a side and a numerical offset. The encoder must supply a representative for every such coordinate. Decoding that representative must recover the coordinate. Different codes may represent the same coordinate. Comparison must agree in both directions with the order on coordinates, and the colour must agree with the parity of the offset.

The compiler [splits one reporter](../theories/Shared/Difference/Presentation/split.px), runs `twoForward` and [packs the two opens](../theories/Shared/Difference/Presentation/merge.px) into one test with tagged tickets. All of this occurs inside PX. The caller has to provide the coordinate programs. No algorithm for recovering them from comparison and colour alone is assumed. [The presentation problem](PRESENTATIONS.md) explains the importance of that distinction.

[Interleaved codes](../theories/Shared/Difference/Presentation/codes.px) verify these laws concretely. Code $2n$ denotes $n$, and code $2n+1$ denotes $\omega+n$. So code 6 precedes code 1, and their colours are odd and even respectively.

## What a selector would cost

The compiler proves implications conditional on least hits and silence. A further principle could supply the cases. [Stream LPO](../theories/Shared/Difference/Selection/streams.px) says that for every PX program returning a Boolean on every numerical input, either some input returns true or there is no such input. In base PX it is equivalent to each of the following assertions.

* Every partial numerical index test at any index has [a least hit or no hits](../theories/Shared/Difference/Selection/least.px).
* [Two index reporters](../theories/Shared/Difference/Selection/blocks.px) have a least lower hit, or the lower one is silent and the same alternatives hold for the upper one.
* The corresponding [one-block and two-block open tests](../theories/Shared/Difference/Selection/opens.px) have those outcomes on any name.

Bounded scans turn a partial reporter into a total detection stream. LPO settles whether a hit exists. Given one, filter for smaller hits and repeat by induction on its numerical bound. Conversely a single possible rank, zero, suffices to detect a positive bit. For open tests the reverse compiler preserves each rank, and going the other way a numerical ticket can simply be the index of a positive bit.

[Diagonalization](../theories/Shared/Difference/Selection/diagonal.px) proves that no single PX program correctly decides the stream question on all total bit streams. A proposed decider would decide whether a reporter ever reports. Construct a reporter which consults this decision on its own code and reports zero precisely on a negative answer. Either answer contradicts its specification.

The equivalences are object-language implications. The diagonal theorem rules out a **program** realizing a uniform decision. It does not by itself prove independence of the logical disjunction. PX quantifies over program codes. The separate [Agda selection theorem](../agda/Shared/Difference/Selection.agda) quantifies over streams in Agda and works for inhabited well-founded orders with decidable comparison. Markov's principle starts with double-negated existence, which a selector is not given.

## What could generalize next

The natural endpoint is one PX compiler and one correctness theorem parameterized by a finite list of blocks. Each infinite block supplies comparison, colour, cost combination and scoring programs with their laws. The presentation also supplies block boundaries and conversion between global and local ranks. Singletons have their own rule. The compiler should construct the traces and open tests from raw reporters, as it does here. [Agda already proves the general argument given traces](../agda/Shared/Difference/Translation.agda). A useful completion test is whether a new Cantor expression needs just presentation data and proofs of the laws, with no changes to the compiler or its proof.

The ordinal labelling a difference test measures the ranks available to the test. The [proof-theoretic strength of PX](METATHEORY.md) concerns which induction and soundness principles PX can justify. A proof that translates tests conditional on least hits or silence need never prove that every input order is well-founded. A larger instance alone therefore gives no new lower bound on the strength of PX.

Two extensions would test different parts of that generalization. Both remain proposals.

* For $\omega^2$, try a single table with pair costs. Parameterize the scanner by a valid-rank test, a total comparison on valid ranks and a total binary colour. The needed invariant says that a finite minimum is genuine and every report eventually bounds the scanner. In the switching proof a later change would give a cheaper compatible record. This uses only finite-stage induction. The gate and parity calculations are already available. The missing PX proofs must connect the new scanner to the copier, record compatibility and scoring. Well-foundedness enters when interpreting the outcome alternatives for arbitrary nonempty hit sets.
* For $\omega\cdot k$ with finite $k$, try recursive block elimination. At each cut, a whole tuple of lower tests would take the place of a single lower test. The crucial induction step would turn the failure of an upper odd vote into a compatible hit somewhere below the cut. One must show how the lower tuples combine even when different completions supply hits in different blocks. The two-block proof only pairs witnesses in one lower block. Adding two more sources without proving that step would leave a gap.

## Examples and verification

[The two-reporter example](../examples/Shared/Difference/blocks.px) uses one candidate with no emissions. The upper reporter immediately returns zero. The lower reporter returns a malformed value at input zero and reports one at later inputs. An upper ticket at stage 1 offers $\omega+2$. At stage 2 the upper layer offers $\omega+0$ and the lower layer offers 3. The lower rank wins even though its local score is larger. All three have empty demands.

[The single-reporter example](../examples/Shared/Difference/codes.px) uses interleaved codes. Running the projection and decoding the rank use additional evaluation depth. The first upper and lower reports occur at stages 5 and 7. The three tickets now return codes 5, 1 and 6, representing the same ranks as above.

[The ordinal gate example](../examples/Shared/Difference/costs.px) combines costs $\omega+2$ and $\omega+3$, joins both demand lists and returns $\omega\cdot2+5$ with an odd vote. Colouring gives $\omega\cdot2+11$. The sum and its coloured version both exceed every rank of the two-block presentation.

```sh
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/blocks.px
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/codes.px
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/costs.px
cabal run -v0 prover-exp -- --no-markov --statements theories/Shared/Difference/Blocks/forward.px
cabal run -v0 prover-exp -- --no-markov --statements theories/Shared/Difference/Blocks/backward.px
cabal test -v0 spec --test-option=-p --test-option='/difference hierarchy/' --test-show-details=direct
```

[The regression group](../test/TheorySpec.hs) checks empty hypotheses and base logic for every theorem in these files. To replay the main entry files through the [PX checker](../self/check.px), build with runtime options enabled and run sequentially. On Linux the following limits apply separately to each process.

```sh
cabal build -j1 exe:prover-exp --ghc-options=-rtsopts
px=$(cabal list-bin exe:prover-exp)
prlimit --as=3221225472 -- "$px" --no-markov --recheck self/check.px \
  theories/Shared/Difference/Blocks/forward.px +RTS --copying-gc -M2g -A8m -F1.25 -s
prlimit --as=3221225472 -- "$px" --no-markov --recheck self/check.px \
  theories/Shared/Difference/Blocks/backward.px +RTS --copying-gc -M2g -A8m -F1.25 -s
```

Both entry files passed with Markov disabled. The measurements include loading the imported files.

| Entry file | Proofs replayed | Peak resident memory | Elapsed time |
| --- | ---: | ---: | ---: |
| `Blocks/forward.px` | 1 | 1,241 MiB | 5 min 59 s |
| `Blocks/backward.px` | 5 | 823 MiB | 9 min 52 s |

Self-replay checks each concrete proof and its citations against the Haskell kernel's sequent. The other PX results in this note were checked by the Haskell kernel. The regression group passed all 61 tests covering 57 modules and four example programs. A complete interpretation of PX in the independent Agda tree numbering would be a separate theorem.
