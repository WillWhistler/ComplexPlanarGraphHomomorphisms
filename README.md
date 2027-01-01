# An effective dichotomy for complex-weighted planar graph homomorphisms, formalized

A Lean 4 formalization of the accompanying paper

> William Whistler, *An effective dichotomy for complex-weighted planar graph
> homomorphisms*, [arXiv:XXXX.XXXXX](https://arxiv.org/abs/XXXX.XXXXX).

A copy is included at [`Papers/plgh.pdf`](Papers/plgh.pdf).
Theorems A–E, all 545 numbered statements of the paper, and the theorems of
the literature on which they rest are verified in Lean 4.

Fix a symmetric `q × q` matrix `M` of algebraic numbers. The problem
`Pl-GH(M)` takes a finite multigraph with loops and parallel edges, promised
to have a crossing-free plane drawing, and asks for the exact value
`Z_M(G) = ∑_σ ∏_e M(σ(src e), σ(dst e))`, where `σ` ranges over the
colourings of the vertices by `0, …, q - 1` and each edge occurrence gives one
factor. The classification says which of these problems are in `FP` and
which are `#P`-hard, and decides it from the matrix.

## Theorems

### The dichotomy and its decidability

A presentation of `M` is a number field with rational coordinates, an
embedding into `Qbar`, and the entries of `M` in that field. Every algebraic
matrix has a presentation. For every presentation the problem has a
polynomial-time algorithm or is `#P`-hard under polynomial-time adaptive
exact Turing reductions. A total computable function `classify` on finite
rational descriptions of presentations gives the same answer on any two
presentations of one matrix. The answer `true` gives a polynomial-time
algorithm and the answer `false` gives `#P`-hardness. The dichotomy and the
classifier are consequences of Theorem A; the classifier is Theorem 39.4.
[`CertifiedSymPlGH.presentationCoverage`](Solution.lean#L38) ·
[`CertifiedSymPlGH.dichotomy`](Solution.lean#L42) ·
[`CertifiedSymPlGH.decidability`](Solution.lean#L47)

### Theorem A. The classification

`Pl-GH(M)` is in `FP` if every block of `M` is an isolated colour, or a
nonbipartite or bipartite block with a normal form whose Hadamard part has
finite type. Otherwise it is `#P`-hard. Given a code of `M`, it is decidable
whether `M` satisfies this criterion, whether `Pl-GH(M)` is in `FP`, and
whether it is `#P`-hard.
[`CertifiedSymPlGH.theoremA`](Solution.lean#L51)

### Theorem B. The form of a block

A nonbipartite or bipartite block with no normal form has a `#P`-hard
problem. Every normal form has a Hadamard part, and a block in normal form
satisfies the value formula with any Hadamard part on every graph, planar or
not. For a bipartite block the formula holds on every bipartite graph with its
sides named. The problems of a block and of any Hadamard part of a normal form
of it reduce to each other in polynomial time.
[`CertifiedSymPlGH.theoremB`](Solution.lean#L55)

### Theorem C. Twinned Hadamard matrices

The problem of a twinned Hadamard matrix is in `FP` if the matrix has finite
type and `#P`-hard if it has infinite type. For a twinned Hadamard matrix
that is the matrix of a bipartite block, the type is that of the block and
the problem is that of its symmetric matrix.
[`CertifiedSymPlGH.theoremC`](Solution.lean#L59)

### Theorem D. Recognition of finite type

Given a code of a twinned Hadamard matrix, it is decidable whether the matrix
has finite type. For the matrix of a bipartite block, it is decidable given
the number of rows and a code of the symmetric matrix.
[`CertifiedSymPlGH.theoremD`](Solution.lean#L63)

### Theorem E. Finite type of the matrix

If `M` has finite type, then `Pl-GH(M)` is in `FP`. Finite type means that at
each number of terminals the planar gadgets of `M` realize only finitely many
functions up to scalar multiples.
[`CertifiedSymPlGH.theoremE`](Solution.lean#L67)

### Theorems from the literature

The hardness proofs end in the planar nonnegative dichotomy of Cai and Tang
and of Liu and Meng (Theorem 2.4), and in the dichotomy of Cai and Fu for
planar Boolean #CSP (Theorem 2.6). The statements about problems on all
graphs use the nonnegative dichotomy on all graphs (Theorem 2.5). The
development proves all three, together with the unit equation theorem over
number fields and the Jordan–Schoenflies theorem.
[Planar nonnegative dichotomy](PlanarHom/MainDichotomiesClosed.lean) ·
[All graphs](SymPlGH/Problem/GraphMatrixBG/GraphMatrixBGUnconditionalHardSource.lean) ·
[Planar Boolean #CSP](SymPlGH/Paper/PrintedForms/BooleanCSPPrinted.lean) ·
[Unit equation](DiophantineApproximation/UnitEquationSeveral.lean) ·
[Jordan–Schoenflies](Schoenflies/UnconditionalSchoenflies.lean)

## Models and proof structure

[Challenge.lean](Challenge.lean) imports Mathlib alone and contains every
definition used in the statements. Its last namespace, `CertifiedSymPlGH`,
states eleven theorems with `sorry`: the eight above and the injectivity of
the natural-number, field-value and plane-input encodings.
[Solution.lean](Solution.lean) proves the same eleven theorems from the
library. Section 53 of the paper prints the challenge file with a reading of
each definition.

Exact values are given in rational coordinates of a fixed number field, and
the instance is an explicit code of a multigraph with a plane promise.
Polynomial time and hardness are stated for Mathlib's multi-stack Turing
machines (`Turing.TM2ComputableInPolyTime`) on the encodings of
`Challenge.lean`. `#P` is defined by polynomial-time certificate verifiers,
and hardness uses polynomial-time adaptive exact Turing reductions. The
dichotomy does not select the alternative that holds for a given matrix;
Theorem A does. The classifier reads the coordinates of the unit, of the
products of the basis vectors and of the matrix entries, and not the
embedding into `Qbar`.

The definitions differ from those of Sections 2 and 3 of the paper in points
of form that change no statement; Table 99 in Section 53.13 lists them with
the reasons. Line numbers refer to `Challenge.lean`.

- `FiniteType` (lines 531–533) and `FiniteTypeBlock` (lines 561–565) ask the
  condition at every number `n` of terminals, `n = 0` included, where it
  always holds.
- `sidedGadgetValue` (lines 541–548) extends the value of a gadget with sides
  by zero to tuples that give a terminal a colour of the wrong side, and
  `IsSidedGadgetValue` (lines 550–556) admits declarations of sides with two
  adjacent vertices on one side, whose value is zero.
- The field `signVector` of `Twins` (line 609) is free at a vanishing degree,
  where the local factor `Twins.localFactor` (lines 633–636) is zero, and
  `profileVector` (line 605) is a function on all of `Qbar`.
- The order `q = 0` is admitted, and the hypothesis `0 < q` appears in
  Theorem B(1) and B(3) (lines 836, 840, 892, 896). In `Reduces`
  (lines 805–807) the two presentations may lie over different number fields.
- For a bipartite block with matrix `B`, Theorems B, C and D speak of a
  presentation of `double B` (lines 497–499), the symmetric matrix of `B`
  with the rows first.

The last sentence of Theorem B(3) holds for every reduction and is proved
once in [ReductionTransfers.lean](SymPlGH/Paper/Classification/ReductionTransfers.lean).

The metadata records the correspondence with the paper, the modelling choices
and the proof checks. [Formalization metadata](formalization.yaml)

The proof library is rooted at `SymPlGH.lean`, and `Paper.lean` imports the
formal statements of the other numbered statements of the paper, whose
footnotes name their declarations. [Library entry point](SymPlGH.lean) ·
[Numbered statements](Paper.lean)

- [Final.lean](SymPlGH/Assembly/Final.lean) proves the dichotomy and the
  decidability statement together. Theorems A–E come from
  [Theorems.lean](SymPlGH/Paper/Classification/Theorems.lean) and
  [TheoremsBasic.lean](SymPlGH/Paper/Classification/TheoremsBasic.lean).
- The problem reduces to connected blocks without zero entries. Each has no
  normal form and is hard, or has a normal form with a Hadamard part whose
  problem reduces to it both ways (Theorem B, Sections 18 to 25).
  [Support](SymPlGH/Problem/ConnectedSupportAssembly.lean) ·
  [Structure](SymPlGH/Structure/Closed.lean)
- A twinned Hadamard matrix of infinite type is hard (Theorem C, Sections 26
  to 38).
  [Nonbipartite](SymPlGH/Hardness/Ordinary/OrdinaryNecessityClosed.lean) ·
  [Bipartite](SymPlGH/Hardness/Sorted/SortedNecessityClosed.lean)
- A matrix of finite type is evaluated by the even and odd cyclic evaluators
  and the typed parity evaluator (Theorems 14.1, 15.1 and 17.1).
  [Even and odd evaluators](SymPlGH/Paper/Section14EvenInFP.lean) ·
  [Odd moment](SymPlGH/Evaluation/Ordinary/Normal.lean)
- The classifier runs the block algorithm of Theorem 40.1 on the code and
  decides finite type of each returned matrix by the finite disjunction of
  Theorem 45.2.
  [Block algorithm](SymPlGH/Paper/BlockAlgorithmHadamardPart.lean) ·
  [Finite disjunction](SymPlGH/Paper/FiniteDisjunctionPrinted.lean)

## Build and verify

Install Elan and run the following commands from the repository root. The
project pins Lean `v4.37.1` ([lean-toolchain](lean-toolchain)) and Mathlib at
tag `v4.37.1`, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
([lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json)).
On Linux, `lake comparator` uses Bubblewrap (`bwrap`) with unprivileged user
namespaces or a setuid installation.

```sh
lake exe cache get
lake build SymPlGH Challenge Solution Paper
lake comparator
```

Lean Comparator matches the eleven theorems of `Solution.lean` with their
statements in `Challenge.lean` and replays the proofs in the Lean kernel,
permitting only `propext`, `Classical.choice` and `Quot.sound`.
[Benchmark](Challenge.lean) · [Proofs](Solution.lean) ·
[Comparator configuration](comparator.json)

## Dependencies

Mathlib is the only direct Lake dependency. The other libraries are included
as source, and copied and adapted modules record their origin and license in
their file headers. [Toolchain](lean-toolchain) ·
[Lake configuration](lakefile.toml)

`PlanarHom/` and the multigraph, plane-drawing and graph-code interfaces of
the statement come from planar-homomorphisms-lean.
[Source](https://github.com/liuchliuch/planar-homomorphisms-lean) ·
[Apache-2.0 notice](licenses/PlanarHom-Apache-2.0.txt)

`ArithmeticHeights/` and `DiophantineApproximation/` contain modules from
Ralf Stephan's Subspace-Theorems, which prove the unit equation theorem.
[Source revision](https://github.com/rwst/Subspace-Theorems/tree/30cdebcd87e4d990b3f08e1b3828b3bda7883c06) ·
[Provenance](third_party/subspace-theorems/README.md) ·
[Apache-2.0 notice](third_party/subspace-theorems/LICENSE)

`Schoenflies/` contains modules from schoenflies-lean, which prove the
Jordan–Schoenflies theorem.
[Source revision](https://github.com/alonamaloh/schoenflies-lean/tree/5a3d032a7410437291bcc5cf0a737292401915e6) ·
[Provenance](third_party/schoenflies/UPSTREAM.md) ·
[Apache-2.0 notice](third_party/schoenflies/LICENSE)

`SymPlGH/Decision/Lists.lean` and `SymPlGH/Decision/Wire.lean` contain
primitive-recursion and list-section lemmas from TauCeti.
[Source](https://github.com/TauCetiProject/TauCeti) ·
[Apache-2.0 notice](licenses/TauCeti-Apache-2.0.txt)

`SymPlGH/Algorithm/Pfaffian/` adapts the Pfaffian block expansion and row
calculus from the OpenAI mathematics repository.
[Source](https://github.com/openai/math) ·
[Apache-2.0 notice](licenses/OAI-Apache-2.0.txt)

## License

Project code is licensed under Apache-2.0. [Project license](LICENSE)

The paper is distributed under the Creative Commons Attribution (CC BY) license.
