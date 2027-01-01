module

public import Mathlib

/-!
# Complex symmetric planar graph-homomorphism dichotomy

This file imports only Mathlib and contains every definition needed to audit
the statement. The namespace blocks before the last are exact copies of the
canonical library definitions. The admitted theorems are the three encoding
injectivity obligations, exact-presentation coverage, the dichotomy and its
decidability with the matrix as input, and Theorems A to E of the
classification: the criterion, the form of a block with its value formula,
twinned Hadamard matrices, the recognition of finite type, and finite type
of the matrix.

An instance is an explicitly encoded finite multigraph with loops and parallel
edges, promised to have a crossing-free plane drawing. The colour interaction
is a fixed symmetric matrix over an exact number-field presentation. Every
edge occurrence contributes one matrix entry, including loops. Hardness uses
polynomial-time adaptive exact Turing reductions from every #P problem in the
certificate-verifier model below. The dichotomy asserts no branch selector.
The decidability theorem asserts a computable one on a finite rational
description of the matrix.
-/

@[expose] public section

namespace PlanarCounting.Statement

open unitInterval

/-
The multigraph, plane-drawing and explicit-graph-code interfaces below adapt
`PlanarHom/Basic.lean`, `PlanarHom/PlanarEmbedding.lean` and
`PlanarHom/GraphCode.lean` from the `planar-homomorphisms-lean` repository,
commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

abbrev Qbar := AlgebraicClosure ℚ

/-- A fixed exact number field and its rational-coordinate output convention.
The algorithms and reductions below are for each fixed presentation. -/
structure ExactFieldPresentation where
  K : Type
  [field : Field K]
  [algebra : Algebra ℚ K]
  dimension : ℕ
  coordinates : K ≃ₗ[ℚ] (Fin dimension → ℚ)
  intoQbar : K →+* Qbar

attribute [instance] ExactFieldPresentation.field ExactFieldPresentation.algebra

/-- Edge occurrences are distinct, including parallel edges and loops. -/
structure MultiGraph (V E : Type) where
  src : E → V
  dst : E → V

abbrev Plane := ℝ × ℝ

def Inside (t : I) : Prop := (0 : ℝ) < t ∧ (t : ℝ) < 1

/-- A crossing-free plane drawing. A loop is a curve whose two endpoints
coincide; its open interior is still injective and avoids all vertices. -/
structure PlaneDrawing {V E : Type} (G : MultiGraph V E) where
  point : V → Plane
  point_injective : Function.Injective point
  curve : E → C(I, Plane)
  curve_zero : ∀ e, curve e 0 = point (G.src e)
  curve_one : ∀ e, curve e 1 = point (G.dst e)
  interior_injective : ∀ e f s t, Inside s → Inside t →
    curve e s = curve f t → e = f ∧ s = t
  interior_avoids : ∀ e t, Inside t → ∀ v, curve e t ≠ point v

def MultiGraph.IsPlane {V E : Type} (G : MultiGraph V E) : Prop :=
  Nonempty (PlaneDrawing G)

/-- A finite multigraph with an explicit vertex count and ordered list of
edge occurrences. An edge may have equal endpoints. -/
structure GraphCode where
  vertices : ℕ
  edges : List (ℕ × ℕ)

def GraphCode.Valid (g : GraphCode) : Prop :=
  ∀ e : Fin g.edges.length,
    (g.edges.get e).1 < g.vertices ∧ (g.edges.get e).2 < g.vertices

def GraphCode.toGraph (g : GraphCode) (h : g.Valid) :
    MultiGraph (Fin g.vertices) (Fin g.edges.length) where
  src e := ⟨(g.edges.get e).1, (h e).1⟩
  dst e := ⟨(g.edges.get e).2, (h e).2⟩

/-- The plane promise applies to the abstract graph, not to a supplied
drawing. Isolated vertices remain part of the input. -/
abbrev PlaneGraphInput :=
  {g : GraphCode // ∃ h : g.Valid, (g.toGraph h).IsPlane}

/-! Exact input and output encodings. Vertex counts are unary, so an input
with many isolated vertices has correspondingly many symbols. -/

abbrev Alphabet := Computability.Γ'

def encodeNat (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit

def encodeList {α : Type} (encode : α → List Alphabet)
    (xs : List α) : List Alphabet :=
  [Computability.Γ'.bra] ++
    xs.flatMap (fun x => Computability.Γ'.comma :: encode x) ++
    [Computability.Γ'.ket]

def encodePair {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet) (pair : α × β) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeA pair.1 ++ [Computability.Γ'.comma] ++
    encodeB pair.2 ++ [Computability.Γ'.ket]

def encodeBool (b : Bool) : List Alphabet := [Computability.Γ'.bit b]

def encodeBits (bits : List Bool) : List Alphabet :=
  bits.map Computability.Γ'.bit

def encodeBitPair : List Bool × List Bool → List Alphabet :=
  encodePair encodeBits encodeBits

def encodeInt (z : ℤ) : List Alphabet :=
  Computability.Γ'.bit (decide (z < 0)) :: encodeNat z.natAbs

def encodeRat (q : ℚ) : List Alphabet :=
  encodePair encodeInt encodeNat (q.num, q.den)

def encodeValue (F : ExactFieldPresentation) (x : F.K) : List Alphabet :=
  encodeList encodeRat (List.ofFn (F.coordinates x))

def encodeUnaryNat (n : ℕ) : List Alphabet :=
  List.replicate n (Computability.Γ'.bit true)

def encodeGraphCode (g : GraphCode) : List Alphabet :=
  encodePair encodeUnaryNat
    (encodeList (encodePair encodeNat encodeNat)) (g.vertices, g.edges)

def encodePlaneGraphInput (g : PlaneGraphInput) : List Alphabet :=
  encodeGraphCode g.val

def encodeRecoveryInput {A : Type} (encodeA : A → List Alphabet)
    (input : List Bool × List A) : List Alphabet :=
  encodePair encodeBits (encodeList encodeA) input

/-! The #P source class and costed exact oracle reductions. -/

structure CountingProblem where
  witnessLength : Polynomial ℕ
  accepts : List Bool → List Bool → Bool
  verifier : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBitPair encodeBool
      (fun xy : List Bool × List Bool => accepts xy.1 xy.2))

def CountingProblem.count (problem : CountingProblem)
    (input : List Bool) : ℕ :=
  ∑ witness : Fin (problem.witnessLength.eval input.length) → Bool,
    if problem.accepts input (List.ofFn witness) then 1 else 0

/-- The nonadaptive special case: all queries are generated before any
oracle answer is read. The actual response length is bounded. -/
structure TruthTableReduction {Query Answer : Type}
    (encodeQuery : Query → List Alphabet)
    (encodeAnswer : Answer → List Alphabet)
    (oracle : Query → Answer) (source : List Bool → ℕ) where
  queries : List Bool → List Query
  recover : List Bool × List Answer → ℕ
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList encodeQuery) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeRecoveryInput encodeAnswer)
      encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList encodeQuery (queries input)).length ≤
      bound.eval (encodeBits input).length
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList encodeAnswer ((queries input).map oracle)).length ≤
      bound.eval (encodeBits input).length
  correct : ∀ input : List Bool,
    recover (input, (queries input).map oracle) = source input

/-- Each round may use all exact answers from earlier rounds. After a `none`
decision, subsequent rounds keep the trace unchanged. -/
def adaptiveAnswerTrace {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : List Bool) :
    ℕ → List (List Answer)
  | 0 => []
  | rounds + 1 =>
      let previous := adaptiveAnswerTrace next oracle input rounds
      match next (input, previous) with
      | none => previous
      | some queries => previous ++ [queries.map oracle]

def encodeOption {α : Type} (encode : α → List Alphabet) :
    Option α → List Alphabet
  | none => [Computability.Γ'.bit false]
  | some value => Computability.Γ'.bit true :: encode value

def encodeAdaptiveInput {Answer : Type} (encodeAnswer : Answer → List Alphabet) :
    List Bool × List (List Answer) → List Alphabet :=
  encodePair encodeBits (encodeList (encodeList encodeAnswer))

/-- A polynomial-time Turing reduction with polynomially many rounds, and
polynomial bounds on both actual query and response transcripts. -/
structure AdaptiveOracleReduction {Query Answer : Type}
    (encodeQuery : Query → List Alphabet)
    (encodeAnswer : Answer → List Alphabet)
    (oracle : Query → Answer) (source : List Bool → ℕ) where
  next : List Bool × List (List Answer) → Option (List Query)
  recover : List Bool × List (List Answer) → ℕ
  roundPolynomial : Polynomial ℕ
  nextPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeAdaptiveInput encodeAnswer)
      (encodeOption (encodeList encodeQuery)) next)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeAdaptiveInput encodeAnswer)
      encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ,
    ∀ (input : List Bool) (round : ℕ),
      round < roundPolynomial.eval input.length →
      (encodeOption (encodeList encodeQuery)
        (next (input, adaptiveAnswerTrace next oracle input round))).length ≤
        bound.eval input.length
  responseLengthBound : ∃ bound : Polynomial ℕ,
    ∀ (input : List Bool) (round : ℕ),
      round ≤ roundPolynomial.eval input.length →
      (encodeList (encodeList encodeAnswer)
        (adaptiveAnswerTrace next oracle input round)).length ≤
        bound.eval input.length
  correct : ∀ input : List Bool,
    recover (input,
      adaptiveAnswerTrace next oracle input
        (roundPolynomial.eval input.length)) = source input

/-- Hardness allows either an adaptive reduction or its stronger source-only
nonadaptive special case. -/
def IsTuringHard {Query Answer : Type}
    (encodeQuery : Query → List Alphabet)
    (encodeAnswer : Answer → List Alphabet)
    (oracle : Query → Answer) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (TruthTableReduction encodeQuery encodeAnswer oracle problem.count) ∨
      Nonempty (AdaptiveOracleReduction encodeQuery encodeAnswer oracle problem.count)

def HasPolynomialTimeAlgorithm {Query Answer : Type}
    (encodeQuery : Query → List Alphabet)
    (encodeAnswer : Answer → List Alphabet)
    (oracle : Query → Answer) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeQuery encodeAnswer oracle)

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- An interaction on `q` colours. The equation makes edge orientation
irrelevant, including when the graph has loops or parallel edges. -/
structure SymmetricInteraction (K : Type) (q : ℕ) where
  table : Fin q → Fin q → K
  symmetric : ∀ i j, table i j = table j i

def SymmetricInteraction.map {K L : Type} [NonAssocSemiring K]
    [NonAssocSemiring L] {q : ℕ} (f : K →+* L)
    (M : SymmetricInteraction K q) : SymmetricInteraction L q where
  table i j := f (M.table i j)
  symmetric i j := congrArg f (M.symmetric i j)

/-- One fixed exact rational-coordinate presentation of a symmetric
algebraic interaction. The interaction itself is not part of an instance. -/
structure Presentation (q : ℕ) where
  field : ExactFieldPresentation
  interaction : SymmetricInteraction field.K q

noncomputable def Presentation.denotation {q : ℕ} (P : Presentation q) :
    SymmetricInteraction Qbar q :=
  P.interaction.map P.field.intoQbar

/-- `Pl-GH(M)` on a plane multigraph. An edge occurrence contributes one
matrix factor. A loop therefore contributes `M (σ v) (σ v)` once and adds
two to the graph-theoretic degree, as in the research convention. -/
noncomputable def value {q : ℕ} (P : Presentation q)
    (input : PlaneGraphInput) : P.field.K := by
  classical
  let G := input.val.toGraph (Classical.choose input.property)
  exact ∑ σ : Fin input.val.vertices → Fin q,
    ∏ e : Fin input.val.edges.length,
      P.interaction.table (σ (G.src e)) (σ (G.dst e))

def IsTuringHard {q : ℕ} (P : Presentation q) : Prop :=
  PlanarCounting.Statement.IsTuringHard
    encodePlaneGraphInput (encodeValue P.field) (value P)

def HasPolynomialTimeAlgorithm {q : ℕ} (P : Presentation q) : Prop :=
  PlanarCounting.Statement.HasPolynomialTimeAlgorithm
    encodePlaneGraphInput (encodeValue P.field) (value P)

/-- Every algebraic matrix has at least one fixed exact field presentation.
The complexity alternative below is required for every presentation, so
its truth does not depend on a preferred basis or number-field model. -/
def PresentationCoverage : Prop :=
  ∀ (q : ℕ) (M : SymmetricInteraction Qbar q),
    ∃ P : Presentation q, P.denotation = M

/-- The complex symmetric planar GH dichotomy, with polynomial-time adaptive
exact Turing hardness. There is no assertion selecting a branch. -/
def DichotomyStatement : Prop :=
  PresentationCoverage ∧
    ∀ (q : ℕ) (P : Presentation q),
      IsTuringHard P ∨ HasPolynomialTimeAlgorithm P

end SymPlGH.GHStatement

namespace SymPlGH.Decision

open PlanarCounting.Statement SymPlGH.GHStatement

/-! The matrix as input. A presentation is determined, as a computational
problem, by finitely many rational numbers: the coordinates of the unit, of
the products of the coordinate basis vectors and of the matrix entries. -/

/-- A rational number as its reduced numerator and positive denominator. -/
abbrev RatCode := ℤ × ℕ

def ratCode (x : ℚ) : RatCode := (x.num, x.den)

/-- The coordinates of the unit, the coordinates of `basis i * basis j`
indexed by `i` then `j`, and the coordinates of the entries by row then
column. The number of rows is the order of the matrix and the length of
the first list is the degree of the field. -/
abbrev MatrixCode :=
  List RatCode × List (List (List RatCode)) × List (List (List RatCode))

def valueCode (F : ExactFieldPresentation) (x : F.K) : List RatCode :=
  List.ofFn fun k => ratCode (F.coordinates x k)

/-- The element with coordinate one at `i` and zero elsewhere. -/
def basis (F : ExactFieldPresentation) (i : Fin F.dimension) : F.K :=
  F.coordinates.symm (Pi.single i 1)

/-- The finite description of a presentation given to the classifier. It
determines the field with its coordinates, and the matrix, up to
isomorphism. It is independent of the embedding into `Qbar`. -/
def matrixCode {q : ℕ} (P : Presentation q) : MatrixCode :=
  (valueCode P.field 1,
    List.ofFn fun i => List.ofFn fun j =>
      valueCode P.field (basis P.field i * basis P.field j),
    List.ofFn fun i => List.ofFn fun j =>
      valueCode P.field (P.interaction.table i j))

/-- One total computable function on codes sorts the matrices into two
classes. It gives the same answer on all presentations of one matrix. The
problems of the first class are solvable in polynomial time and those of
the second are hard. `Computable` is Mathlib's notion for the standard
encoding of `MatrixCode`. No value is prescribed at a code of no
presentation. -/
def DecidabilityStatement : Prop :=
  ∃ classify : MatrixCode → Bool, Computable classify ∧
    (∀ {q : ℕ} (P Q : Presentation q),
      P.denotation = Q.denotation →
      classify (matrixCode P) = classify (matrixCode Q)) ∧
    ∀ (q : ℕ) (P : Presentation q),
      (classify (matrixCode P) = true → HasPolynomialTimeAlgorithm P) ∧
      (classify (matrixCode P) = false → IsTuringHard P)

end SymPlGH.Decision

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-! The vocabulary of the classification. Every matrix here has entries in
the algebraic numbers `Qbar`; a statement about a presentation is about its
matrix `P.denotation.table`. -/

/-! ### Values on finite multigraphs

The identities of Theorem B (2) hold on every finite multigraph, plane or
not. -/

/-- The number of edge ends at a vertex. A loop contributes two. -/
noncomputable def degree {V E : Type} [Fintype E] (G : MultiGraph V E)
    (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => G.src e = v).card +
    (Finset.univ.filter fun e => G.dst e = v).card

open Classical in
/-- The value of a matrix on a finite multigraph: the sum over the colourings
of the vertices of one entry per edge occurrence. `GHStatement.value` is
this sum on the graph of a plane input. -/
noncomputable def graphValue {V E C : Type} [Fintype V] [Fintype E] [Fintype C]
    (G : MultiGraph V E) (A : C → C → Qbar) : Qbar :=
  ∑ σ : V → C, ∏ e, A (σ (G.src e)) (σ (G.dst e))

/-- A bipartite multigraph with its sides named: every edge has its end
`left e` on the left side and its end `right e` on the right side. -/
def sidedGraph {VL VR E : Type} (left : E → VL) (right : E → VR) :
    MultiGraph (VL ⊕ VR) E where
  src e := .inl (left e)
  dst e := .inr (right e)

open Classical in
/-- The value of a rectangular matrix on a bipartite multigraph with its
sides named: left vertices are coloured by rows and right vertices by
columns. -/
noncomputable def sidedValue {VL VR E L R : Type} [Fintype VL] [Fintype VR]
    [Fintype E] [Fintype L] [Fintype R] (left : E → VL) (right : E → VR)
    (B : L → R → Qbar) : Qbar :=
  ∑ σ : VL → L, ∑ τ : VR → R, ∏ e, B (σ (left e)) (τ (right e))

open Classical in
/-- The signed Ising sum `I(G, S; κ)`: the sum over the assignments of a bit
to every vertex of a sign `-1` for every vertex of `S` with bit one and a
factor `κ` for every edge whose ends have different bits. -/
noncomputable def signedIsingSum {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph V E) (S : V → Bool) (κ : Qbar) : Qbar :=
  ∑ σ : V → Fin 2,
    (∏ v, if S v = true ∧ σ v = 1 then (-1 : Qbar) else 1) *
      ∏ e, if σ (G.src e) = σ (G.dst e) then 1 else κ

/-! ### Hadamard matrices and twinned Hadamard matrices -/

def IsRootOfUnity (z : Qbar) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1

/-- A Hadamard matrix of order `m`: the entries are roots of unity and
`H H* = m I`, where the conjugate of a root of unity is its inverse. -/
def IsHadamard {m : ℕ} (H : Fin m → Fin m → Qbar) : Prop :=
  (∀ a b, IsRootOfUnity (H a b)) ∧
    ∀ a b, ∑ c, H a c * (H b c)⁻¹ = if a = b then (m : Qbar) else 0

/-- The matrix `D` is `H` with twins: its colours are the pairs `(a, k)` of
an index and a twin number, and
`D (a, k) (a', k') = c θ (a, k) θ (a', k') H a a'` with a nonzero scalar `c`
and roots of unity `θ`. -/
structure Twinned {m : ℕ} (H : Fin m → Fin m → Qbar) {C : Type}
    (D : C → C → Qbar) where
  twins : ℕ
  twins_pos : 0 < twins
  colour : C ≃ Fin m × Fin twins
  scale : Qbar
  scale_ne_zero : scale ≠ 0
  phase : Fin m → Fin twins → Qbar
  phase_root : ∀ a k, IsRootOfUnity (phase a k)
  entry : ∀ a k a' k', D (colour.symm (a, k)) (colour.symm (a', k')) =
    scale * phase a k * phase a' k' * H a a'

/-- The same for a rectangular matrix: rows `(a, k)` and columns `(a', k')`,
with separate numbers of twins and phases on the two sides. -/
structure TwinnedBlock {m : ℕ} (H : Fin m → Fin m → Qbar) {L R : Type}
    (B : L → R → Qbar) where
  rowTwins : ℕ
  colTwins : ℕ
  rowTwins_pos : 0 < rowTwins
  colTwins_pos : 0 < colTwins
  rowColour : L ≃ Fin m × Fin rowTwins
  colColour : R ≃ Fin m × Fin colTwins
  scale : Qbar
  scale_ne_zero : scale ≠ 0
  rowPhase : Fin m → Fin rowTwins → Qbar
  colPhase : Fin m → Fin colTwins → Qbar
  rowPhase_root : ∀ a k, IsRootOfUnity (rowPhase a k)
  colPhase_root : ∀ a k, IsRootOfUnity (colPhase a k)
  entry : ∀ a k a' k', B (rowColour.symm (a, k)) (colColour.symm (a', k')) =
    scale * rowPhase a k * colPhase a' k' * H a a'

/-- A twinned Hadamard matrix: a symmetric Hadamard matrix of some order
`m ≥ 1` with twins. -/
def IsTwinnedHadamard {C : Type} (D : C → C → Qbar) : Prop :=
  ∃ (m : ℕ) (H : Fin m → Fin m → Qbar), 0 < m ∧ IsHadamard H ∧
    (∀ a b, H a b = H b a) ∧ Nonempty (Twinned H D)

/-- A twinned Hadamard matrix as the matrix of a bipartite block. The
Hadamard matrix need not be symmetric. -/
def IsTwinnedHadamardBlock {L R : Type} (B : L → R → Qbar) : Prop :=
  ∃ (m : ℕ) (H : Fin m → Fin m → Qbar), 0 < m ∧ IsHadamard H ∧
    Nonempty (TwinnedBlock H B)

/-! ### Bipartite blocks -/

/-- The symmetric matrix of a rectangular matrix `B` on the colours of both
sides: `B` between a row and a column, in either order, and zero between two
colours of one side. -/
noncomputable def sumTable {L R : Type} (B : L → R → Qbar) : L ⊕ R → L ⊕ R → Qbar
  | .inl x, .inr y => B x y
  | .inr y, .inl x => B x y
  | _, _ => 0

/-- The same matrix on `l + r` colours, the rows first. The problem of a
bipartite block with matrix `B` is the problem of this matrix. -/
noncomputable def double {l r : ℕ} (B : Fin l → Fin r → Qbar) :
    Fin (l + r) → Fin (l + r) → Qbar :=
  fun i j => sumTable B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-! ### Gadgets and finite type -/

/-- A drawing of a gadget with `n` terminals: a crossing-free plane drawing
with the terminals on the horizontal axis in increasing order and every
other vertex and every edge interior in the open upper half-plane. -/
structure TerminalDrawing {n : ℕ} {V E : Type}
    (G : MultiGraph (Fin n ⊕ V) E) where
  drawing : PlaneDrawing G
  terminal_axis : ∀ i : Fin n, (drawing.point (.inl i)).2 = 0
  terminal_order : StrictMono fun i : Fin n => (drawing.point (.inl i)).1
  inner_above : ∀ v : V, 0 < (drawing.point (.inr v)).2
  curve_above : ∀ e t, Inside t → 0 < (drawing.curve e t).2

open Classical in
/-- The value of a gadget at colours `x` of its terminals: the sum over the
colourings of the inner vertices of one entry per edge occurrence. -/
noncomputable def gadgetValue {C V E : Type} [Fintype C] [Fintype V]
    [Fintype E] {n : ℕ} (M : C → C → Qbar) (G : MultiGraph (Fin n ⊕ V) E)
    (x : Fin n → C) : Qbar :=
  ∑ σ : V → C, ∏ e, M (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e))

def IsGadgetValue {C : Type} [Fintype C] (M : C → C → Qbar) (n : ℕ)
    (f : (Fin n → C) → Qbar) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ f = gadgetValue M G

/-- Finite type of a matrix: for every number of terminals there are
finitely many functions such that the value of every gadget is a scalar
multiple of one of them. -/
def FiniteType {C : Type} [Fintype C] (M : C → C → Qbar) : Prop :=
  ∀ n : ℕ, ∃ S : Finset ((Fin n → C) → Qbar),
    ∀ f, IsGadgetValue M n f → ∃ g ∈ S, ∃ c : Qbar, f = c • g

open Classical in
/-- The value of a gadget with sides for a rectangular matrix `B`. Every
vertex is declared to be on the left (`false`) or on the right (`true`); the
sum is over the colourings of the inner vertices by rows on the left and
columns on the right. The value is zero at a tuple that does not give a row
to each left terminal and a column to each right terminal. -/
noncomputable def sidedGadgetValue {L R V E : Type} [Fintype L] [Fintype R]
    [Fintype V] [Fintype E] {n : ℕ} (B : L → R → Qbar)
    (G : MultiGraph (Fin n ⊕ V) E) (side : Fin n ⊕ V → Bool)
    (x : Fin n → L ⊕ R) : Qbar :=
  ∑ σ : V → L ⊕ R,
    if ∀ v, (Sum.elim x σ v).isRight = side v then
      ∏ e, sumTable B (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e))
    else 0

def IsSidedGadgetValue {L R : Type} [Fintype L] [Fintype R]
    (B : L → R → Qbar) {n : ℕ} (sides : Fin n → Bool)
    (f : (Fin n → L ⊕ R) → Qbar) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ ∃ inner : V → Bool,
      f = sidedGadgetValue B G (Sum.elim sides inner)

/-- Finite type of a bipartite block with matrix `B`: the same condition for
the gadgets with sides, at every choice of sides for the terminals. This is
not finite type of the symmetric matrix `double B`. -/
def FiniteTypeBlock {L R : Type} [Fintype L] [Fintype R]
    (B : L → R → Qbar) : Prop :=
  ∀ (n : ℕ) (sides : Fin n → Bool),
    ∃ S : Finset ((Fin n → L ⊕ R) → Qbar),
      ∀ f, IsSidedGadgetValue B sides f → ∃ g ∈ S, ∃ c : Qbar, f = c • g

/-! ### The normal form of a block -/

/-- The factor of the Ising bits: `∏ j, κ j ^ [s j ≠ s' j]`. -/
noncomputable def isingFactor {e : ℕ} (κ : Fin e → Qbar) (s s' : Fin e → Fin 2) : Qbar :=
  ∏ j, if s j = s' j then 1 else κ j

/-- The sign `(-1) ^ (b · s)` of a bit vector `s`, for `b` in `𝔽₂ ^ e`
written with `true` for one. -/
noncomputable def sign {e : ℕ} (b : Fin e → Bool) (s : Fin e → Fin 2) : Qbar :=
  ∏ j, if b j = true ∧ s j = 1 then -1 else 1

open Classical in
/-- The profile of the twin class `(s, a)` at degree `d`: its component at
`ρ` is the sum of the `d`th powers of the phases of the twins of magnitude
`ρ`. -/
noncomputable def profile {e m t : ℕ} (magnitude : Fin t → Qbar)
    (phase : (Fin e → Fin 2) → Fin m → Fin t → Qbar)
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) : Qbar → Qbar :=
  fun ρ => ∑ k, if magnitude k = ρ then phase s a k ^ d else 0

/-- The twins of one side of a normal form with `bits` Ising bits and a
Hadamard factor of order `order`: their number, the magnitudes, the phases,
and the data of the two laws. At every degree `d` the profile of the class
`(s, a)` is `(-1) ^ (b d · s) * ε d a` times one vector `π d`, with `ε d a` a
root of unity or zero (`laws`). At `s = 0` this is the profile law, and the
dependence on `s` is the sign law. At a degree at which every class
vanishes, the multipliers `ε d a` are zero. -/
structure Twins (bits order : ℕ) where
  count : ℕ
  count_pos : 0 < count
  magnitude : Fin count → Qbar
  magnitude_ne_zero : ∀ k, magnitude k ≠ 0
  /-- Two magnitudes differ by a root of unity only if they are equal. -/
  magnitude_reduced : ∀ k l,
    IsRootOfUnity (magnitude k / magnitude l) → magnitude k = magnitude l
  phase : (Fin bits → Fin 2) → Fin order → Fin count → Qbar
  phase_root : ∀ s a k, IsRootOfUnity (phase s a k)
  /-- The vector `π d`. -/
  profileVector : ℕ → Qbar → Qbar
  /-- The multipliers `ε d a`. -/
  multiplier : ℕ → Fin order → Qbar
  /-- The vectors `b d`. -/
  signVector : ℕ → Fin bits → Bool
  multiplier_root : ∀ d a, IsRootOfUnity (multiplier d a) ∨ multiplier d a = 0
  laws : ∀ d s a, profile magnitude phase s a d =
    (sign (signVector d) s * multiplier d a) • profileVector d
  multiplier_vanishing : ∀ d, (∀ s a, profile magnitude phase s a d = 0) →
    ∀ a, multiplier d a = 0

/-- A vanishing degree: every twin class vanishes at `d`. -/
def Twins.Vanishes {bits order : ℕ} (T : Twins bits order) (d : ℕ) : Prop :=
  ∀ s a, profile T.magnitude T.phase s a d = 0

/-- The condition on the twins of a Hadamard part, on one side: at every
degree `d` the sum of the `d`th powers of the phases `ψ` over the twins of
index `a` is `p d` times the multiplier `ε d a`, and `p d` is not zero unless
`d` is a vanishing degree. -/
def Twins.HasPowerSums {bits order : ℕ} (T : Twins bits order) {t : ℕ}
    (ψ : Fin order → Fin t → Qbar) (p : ℕ → Qbar) : Prop :=
  (∀ d, ¬ T.Vanishes d → p d ≠ 0) ∧
    ∀ d a, ∑ k, ψ a k ^ d = p d * T.multiplier d a

open Classical in
/-- The local factor `r(d)` of one side, for the numbers `p d` of a Hadamard
part: `(∑ ρ, ρ ^ d * (π d) ρ) / p d`, the sum over the distinct magnitudes,
and zero at a vanishing degree. -/
noncomputable def Twins.localFactor {bits order : ℕ} (T : Twins bits order)
    (p : ℕ → Qbar) (d : ℕ) : Qbar :=
  if T.Vanishes d then 0
  else (∑ ρ ∈ Finset.univ.image T.magnitude, ρ ^ d * T.profileVector d ρ) / p d

/-- A normal form of a nonbipartite block `A`. The colours are the triples
`(s, a, k)` of a bit vector, an index and a twin number, and
`A (s, a, k) (s', a', k') =
  λ * ∏ j, κ j ^ [s j ≠ s' j] * H a a' * (ρ k * ρ k') * (θ (s, a, k) * θ (s', a', k'))`
with a nonzero scalar `λ`, couplings `κ j` other than `0`, `±1`, `±i`, a
symmetric Hadamard factor `H`, and magnitudes `ρ` and phases `θ` that
satisfy the laws. -/
structure NormalForm {X : Type} (A : X → X → Qbar) where
  bits : ℕ
  order : ℕ
  order_pos : 0 < order
  twins : Twins bits order
  colour : X ≃ (Fin bits → Fin 2) × Fin order × Fin twins.count
  scale : Qbar
  scale_ne_zero : scale ≠ 0
  coupling : Fin bits → Qbar
  coupling_ne_zero : ∀ j, coupling j ≠ 0
  /-- The coupling is not `±1` or `±i`. -/
  coupling_pow_four_ne_one : ∀ j, coupling j ^ 4 ≠ 1
  hadamard : Fin order → Fin order → Qbar
  hadamard_isHadamard : IsHadamard hadamard
  hadamard_symm : ∀ a b, hadamard a b = hadamard b a
  entry : ∀ s a k s' a' k',
    A (colour.symm (s, a, k)) (colour.symm (s', a', k')) =
      scale * isingFactor coupling s s' * hadamard a a' *
        (twins.magnitude k * twins.magnitude k') *
        (twins.phase s a k * twins.phase s' a' k')

/-- A normal form of the matrix `B` of a bipartite block. The rows are
triples `(s, a, k)` and the columns triples `(s', a', k')`; the bits, the
couplings and the Hadamard factor, which need not be symmetric, are common
to the two sides, and each side has its own twins. -/
structure BipartiteNormalForm {L R : Type} (B : L → R → Qbar) where
  bits : ℕ
  order : ℕ
  order_pos : 0 < order
  rows : Twins bits order
  cols : Twins bits order
  rowColour : L ≃ (Fin bits → Fin 2) × Fin order × Fin rows.count
  colColour : R ≃ (Fin bits → Fin 2) × Fin order × Fin cols.count
  scale : Qbar
  scale_ne_zero : scale ≠ 0
  coupling : Fin bits → Qbar
  coupling_ne_zero : ∀ j, coupling j ≠ 0
  coupling_pow_four_ne_one : ∀ j, coupling j ^ 4 ≠ 1
  hadamard : Fin order → Fin order → Qbar
  hadamard_isHadamard : IsHadamard hadamard
  entry : ∀ s a k s' a' k',
    B (rowColour.symm (s, a, k)) (colColour.symm (s', a', k')) =
      scale * isingFactor coupling s s' * hadamard a a' *
        (rows.magnitude k * cols.magnitude k') *
        (rows.phase s a k * cols.phase s' a' k')

def HasNormalForm {X : Type} (A : X → X → Qbar) : Prop :=
  Nonempty (NormalForm A)

def HasBipartiteNormalForm {L R : Type} (B : L → R → Qbar) : Prop :=
  Nonempty (BipartiteNormalForm B)

/-! ### Hadamard parts -/

/-- `D` as a Hadamard part of the normal form `F`: the Hadamard factor of
`F` with twins, with scalar one, whose sums of powers of the phases are the
multipliers of `F` up to the factors `factor d`. -/
structure HadamardPart {X : Type} {A : X → X → Qbar} (F : NormalForm A)
    {C : Type} (D : C → C → Qbar) where
  twinned : Twinned F.hadamard D
  scale_eq_one : twinned.scale = 1
  /-- The numbers `p d`. -/
  factor : ℕ → Qbar
  powerSums : F.twins.HasPowerSums twinned.phase factor

/-- The same for a bipartite normal form, with the condition on each
side. -/
structure BipartiteHadamardPart {L R : Type} {B : L → R → Qbar}
    (F : BipartiteNormalForm B) {L' R' : Type} (D : L' → R' → Qbar) where
  twinned : TwinnedBlock F.hadamard D
  scale_eq_one : twinned.scale = 1
  rowFactor : ℕ → Qbar
  colFactor : ℕ → Qbar
  rowPowerSums : F.rows.HasPowerSums twinned.rowPhase rowFactor
  colPowerSums : F.cols.HasPowerSums twinned.colPhase colFactor

/-- A nonbipartite block has a normal form with a Hadamard part of finite
type. -/
def HasFiniteTypeForm {X : Type} (A : X → X → Qbar) : Prop :=
  ∃ (F : NormalForm A) (r : ℕ) (D : Fin r → Fin r → Qbar),
    Nonempty (HadamardPart F D) ∧ FiniteType D

/-- The matrix of a bipartite block has a normal form with a Hadamard part
of finite type, as a bipartite block. -/
def HasFiniteTypeBipartiteForm {L R : Type} (B : L → R → Qbar) : Prop :=
  ∃ (F : BipartiteNormalForm B) (l r : ℕ) (D : Fin l → Fin r → Qbar),
    Nonempty (BipartiteHadamardPart F D) ∧ FiniteTypeBlock D

/-! ### Blocks and the criterion -/

/-- The colours of the block of `x`: those joined to `x` by a path of
nonzero entries. -/
def blockOf {X : Type} (M : X → X → Qbar) (x : X) : Set X :=
  {y | Relation.ReflTransGen (fun u v => M u v ≠ 0) x y}

/-- The condition of Theorem A on the block with colours `C`. It is an
isolated colour, one colour with entry zero; or it is a nonbipartite block
with a normal form that has a Hadamard part of finite type; or its colours
fall into two sides with zero entries inside each side, and the matrix
between the sides has a normal form with a Hadamard part of finite type. A
matrix in normal form has no zero entry and at least one row and column. -/
def BlockCriterion {X : Type} (M : X → X → Qbar) (C : Set X) : Prop :=
  (∃ x, C = {x} ∧ M x x = 0) ∨
    HasFiniteTypeForm (fun x y : C => M x.1 y.1) ∨
    ∃ side : C → Bool, (∀ x y : C, side x = side y → M x.1 y.1 = 0) ∧
      HasFiniteTypeBipartiteForm
        (fun (x : {x : C // side x = false}) (y : {y : C // side y = true}) =>
          M x.1.1 y.1.1)

/-- The criterion: every block of the matrix of `P` is an isolated colour,
or is nonbipartite or bipartite and has a normal form with a Hadamard part
of finite type. -/
def Criterion {q : ℕ} (P : Presentation q) : Prop :=
  ∀ x, BlockCriterion P.denotation.table (blockOf P.denotation.table x)

/-! ### Reductions between problems -/

/-- The answers of the first rounds of a reduction on `input`. Each round
may use all exact answers from earlier rounds; after a `none` decision the
trace is unchanged. -/
def answerTrace {Input Query Answer : Type}
    (next : Input × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : Input) : ℕ → List (List Answer)
  | 0 => []
  | rounds + 1 =>
      let previous := answerTrace next oracle input rounds
      match next (input, previous) with
      | none => previous
      | some queries => previous ++ [queries.map oracle]

/-- A polynomial-time Turing reduction of the function `source` to the
function `oracle`, with polynomially many rounds and polynomial bounds on
the query and response transcripts, in the length of the encoded input. -/
structure OracleReduction {Input Output Query Answer : Type}
    (encodeInput : Input → List Alphabet) (encodeOutput : Output → List Alphabet)
    (encodeQuery : Query → List Alphabet) (encodeAnswer : Answer → List Alphabet)
    (oracle : Query → Answer) (source : Input → Output) where
  next : Input × List (List Answer) → Option (List Query)
  recover : Input × List (List Answer) → Output
  roundPolynomial : Polynomial ℕ
  nextPolynomialTime : Nonempty (Turing.TM2ComputableInPolyTime
    (encodePair encodeInput (encodeList (encodeList encodeAnswer)))
    (encodeOption (encodeList encodeQuery)) next)
  recoveryPolynomialTime : Nonempty (Turing.TM2ComputableInPolyTime
    (encodePair encodeInput (encodeList (encodeList encodeAnswer))) encodeOutput recover)
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ (input : Input) (round : ℕ),
    round < roundPolynomial.eval (encodeInput input).length →
    (encodeOption (encodeList encodeQuery)
      (next (input, answerTrace next oracle input round))).length ≤
      bound.eval (encodeInput input).length
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ (input : Input) (round : ℕ),
    round ≤ roundPolynomial.eval (encodeInput input).length →
    (encodeList (encodeList encodeAnswer) (answerTrace next oracle input round)).length ≤
      bound.eval (encodeInput input).length
  correct : ∀ input : Input, recover (input, answerTrace next oracle input
    (roundPolynomial.eval (encodeInput input).length)) = source input

/-- The problem of `P` reduces to the problem of `Q`: the value of a plane
multigraph for `P` is computed in polynomial time with an oracle for the
values of plane multigraphs for `Q`. -/
def Reduces {q n : ℕ} (P : Presentation q) (Q : Presentation n) : Prop :=
  Nonempty (OracleReduction encodePlaneGraphInput (encodeValue P.field)
    encodePlaneGraphInput (encodeValue Q.field) (value Q) (value P))

/-! ### The theorems -/

/-- **Theorem A.** If the matrix satisfies the criterion its problem is in
FP, and otherwise it is `#P`-hard. The criterion, membership in FP and
`#P`-hardness are each decided by a total computable function on matrix
codes. -/
def TheoremA : Prop :=
  (∀ (q : ℕ) (P : Presentation q),
      (Criterion P → HasPolynomialTimeAlgorithm P) ∧
      (¬ Criterion P → IsTuringHard P)) ∧
  (∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q),
        test (matrixCode P) = true ↔ Criterion P) ∧
  (∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q),
        test (matrixCode P) = true ↔ HasPolynomialTimeAlgorithm P) ∧
  (∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q),
        test (matrixCode P) = true ↔ IsTuringHard P)

/-- **Theorem B (1).** A nonbipartite block with no normal form has a
`#P`-hard problem, and so has a bipartite block whose matrix has no normal
form. A nonbipartite block is a symmetric matrix without zero entry on at
least one colour; a bipartite block is given by its matrix `B`, without zero
entry and with at least one row and one column, and its problem is that of
`double B`. -/
def TheoremB1 : Prop :=
  (∀ (q : ℕ) (P : Presentation q), 0 < q →
      (∀ x y, P.denotation.table x y ≠ 0) →
      ¬ HasNormalForm P.denotation.table → IsTuringHard P) ∧
  (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
      0 < l → 0 < r → (∀ x y, B x y ≠ 0) → P.denotation.table = double B →
      ¬ HasBipartiteNormalForm B → IsTuringHard P)

/-- **Theorem B (2), the value formula.** Every normal form has a Hadamard
part, nonbipartite or bipartite. For a nonbipartite block `A` in normal form,
a Hadamard part `D` of it and every finite multigraph `G`,
`Z_A (G) = λ ^ |E| * ∏ v, r(deg v) * ∏ j, I (G, S j; κ j) * Z_D (G)` with
`S j` the set of the vertices `v` such that `b (deg v)` is one at `j`. For
the matrix `B` of a bipartite block the same holds on every bipartite
multigraph with its sides named, with the local factors and the sign
vectors of the rows at the left vertices and those of the columns at the
right vertices. -/
def TheoremB2 : Prop :=
  (∀ (X : Type) (A : X → X → Qbar) (F : NormalForm A),
      ∃ (r : ℕ) (D : Fin r → Fin r → Qbar), Nonempty (HadamardPart F D)) ∧
  (∀ (L R : Type) (B : L → R → Qbar) (F : BipartiteNormalForm B),
      ∃ (l r : ℕ) (D : Fin l → Fin r → Qbar), Nonempty (BipartiteHadamardPart F D)) ∧
  (∀ (X : Type) [Fintype X] (A : X → X → Qbar) (F : NormalForm A)
      (C : Type) [Fintype C] (D : C → C → Qbar) (S : HadamardPart F D)
      (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E),
      graphValue G A =
        F.scale ^ Fintype.card E *
          (∏ v, F.twins.localFactor S.factor (degree G v)) *
          (∏ j, signedIsingSum G
            (fun v => F.twins.signVector (degree G v) j) (F.coupling j)) *
          graphValue G D) ∧
  (∀ (L R : Type) [Fintype L] [Fintype R] (B : L → R → Qbar)
      (F : BipartiteNormalForm B) (L' R' : Type) [Fintype L'] [Fintype R']
      (D : L' → R' → Qbar) (S : BipartiteHadamardPart F D)
      (VL VR E : Type) [Fintype VL] [Fintype VR] [Fintype E]
      (left : E → VL) (right : E → VR),
      sidedValue left right B =
        F.scale ^ Fintype.card E *
          (∏ u, F.rows.localFactor S.rowFactor
            (degree (sidedGraph left right) (.inl u))) *
          (∏ w, F.cols.localFactor S.colFactor
            (degree (sidedGraph left right) (.inr w))) *
          (∏ j, signedIsingSum (sidedGraph left right)
            (fun v => Sum.elim
              (fun _ => F.rows.signVector (degree (sidedGraph left right) v) j)
              (fun _ => F.cols.signVector (degree (sidedGraph left right) v) j)
              v)
            (F.coupling j)) *
          sidedValue left right D)

/-- **Theorem B (3).** For every normal form of a nonbipartite block and
every Hadamard part `D` of it, the problems of the block and of `D` reduce
to each other. The same holds for a bipartite block; a Hadamard part `D` is
then the matrix of a bipartite block, and its problem is that of `double D`.
The problem of a matrix is that of a presentation of it, and the statement
holds for every presentation. -/
def TheoremB3 : Prop :=
  (∀ (q : ℕ) (P : Presentation q), 0 < q → (∀ x y, P.denotation.table x y ≠ 0) →
      ∀ (F : NormalForm P.denotation.table) (n : ℕ) (Q : Presentation n),
        Nonempty (HadamardPart F Q.denotation.table) → Reduces P Q ∧ Reduces Q P) ∧
  (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
      0 < l → 0 < r → (∀ x y, B x y ≠ 0) → P.denotation.table = double B →
      ∀ (F : BipartiteNormalForm B) (l' r' : ℕ) (D : Fin l' → Fin r' → Qbar)
        (Q : Presentation (l' + r')),
        Q.denotation.table = double D → Nonempty (BipartiteHadamardPart F D) →
        Reduces P Q ∧ Reduces Q P)

/-- **Theorem B (the form of a block).** -/
def TheoremB : Prop := TheoremB1 ∧ TheoremB2 ∧ TheoremB3

/-- **Theorem C.** The problem of a twinned Hadamard matrix is in FP if the
matrix has finite type, and `#P`-hard if it has infinite type. For the
matrix of a bipartite block the type is that of the block and the problem
is that of its symmetric matrix. -/
def TheoremC : Prop :=
  (∀ (q : ℕ) (P : Presentation q), IsTwinnedHadamard P.denotation.table →
      (FiniteType P.denotation.table → HasPolynomialTimeAlgorithm P) ∧
      (¬ FiniteType P.denotation.table → IsTuringHard P)) ∧
  (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
      P.denotation.table = double B → IsTwinnedHadamardBlock B →
      (FiniteTypeBlock B → HasPolynomialTimeAlgorithm P) ∧
      (¬ FiniteTypeBlock B → IsTuringHard P))

/-- **Theorem D.** Given a code of a twinned Hadamard matrix, it is
decidable whether the matrix has finite type; and for the matrix of a
bipartite block, given the number of its rows and a code of its symmetric
matrix. No answer is prescribed at other codes. -/
def TheoremD : Prop :=
  (∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q), IsTwinnedHadamard P.denotation.table →
        (test (matrixCode P) = true ↔ FiniteType P.denotation.table)) ∧
  (∃ test : ℕ × MatrixCode → Bool, Computable test ∧
      ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
        P.denotation.table = double B → IsTwinnedHadamardBlock B →
        (test (l, matrixCode P) = true ↔ FiniteTypeBlock B))

/-- **Theorem E.** If the matrix has finite type, its problem is in FP. -/
def TheoremE : Prop :=
  ∀ (q : ℕ) (P : Presentation q),
    FiniteType P.denotation.table → HasPolynomialTimeAlgorithm P

end SymPlGH.Classification

namespace CertifiedSymPlGH

open PlanarCounting.Statement

/-- Binary natural-number codewords distinguish numbers. -/
theorem encodeNat_injective :
    Function.Injective PlanarCounting.Statement.encodeNat := by
  sorry

/-- Rational coordinates distinguish exact field values. -/
theorem encodeValue_injective (F : ExactFieldPresentation) :
    Function.Injective (encodeValue F) := by
  sorry

/-- The public code distinguishes plane multigraph instances. -/
theorem encodePlaneInput_injective :
    Function.Injective encodePlaneGraphInput := by
  sorry

/-- Every finite algebraic symmetric interaction has an exact field model. -/
theorem presentationCoverage : SymPlGH.GHStatement.PresentationCoverage := by
  sorry

/-- The complex symmetric planar GH complexity dichotomy. -/
theorem dichotomy : SymPlGH.GHStatement.DichotomyStatement := by
  sorry

/-- The two classes of the dichotomy are separated by an algorithm taking
the matrix as input. -/
theorem decidability : SymPlGH.Decision.DecidabilityStatement := by
  sorry

/-- Theorem A: the classification by the criterion, with its decidability. -/
theorem theoremA : SymPlGH.Classification.TheoremA := by
  sorry

/-- Theorem B: the form of a block, with the value formula. -/
theorem theoremB : SymPlGH.Classification.TheoremB := by
  sorry

/-- Theorem C: twinned Hadamard matrices. -/
theorem theoremC : SymPlGH.Classification.TheoremC := by
  sorry

/-- Theorem D: finite type of a twinned Hadamard matrix is decidable. -/
theorem theoremD : SymPlGH.Classification.TheoremD := by
  sorry

/-- Theorem E: finite type of the matrix gives a polynomial-time algorithm. -/
theorem theoremE : SymPlGH.Classification.TheoremE := by
  sorry

end CertifiedSymPlGH
