module

public import SymPlGH.Problem.Medial.MedialStrandRootListProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Statement.PlanarCountingCore

/-!
# Dense numeric Ising graph from medial crossing sites

The distinct root dictionary numbers medial strands densely. Each
sparse Ising edge endpoint is replaced by its first index in that
dictionary. The resulting graph record has an explicit unary vertex
count and a framed ordered edge-occurrence row.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MedialIsingDenseProgram.N := SymPlGH.natBitEncoding
open MedialIsingDenseProgram
abbrev U_medialIsingDenseProgram := SymPlGH.unaryNatBitEncoding
abbrev MedialIsingDenseProgram.L := SymPlGH.listBitEncoding N
abbrev MedialIsingDenseProgram.NN := SymPlGH.prodBitEncoding N N
abbrev MedialIsingDenseProgram.Row := SymPlGH.listBitEncoding NN
abbrev MedialIsingDenseProgram.Tables := SymPlGH.prodBitEncoding L L
abbrev MedialIsingDenseProgram.Client := SymPlGH.prodBitEncoding L NN
abbrev MedialIsingDenseProgram.GraphBits := SymPlGH.prodBitEncoding U_medialIsingDenseProgram Row

/-- Exact local encoding of a numeric GH graph code. The vertex
count is unary, so isolated vertices are paid for physically. -/
def isingGraphNumericEncoding : SymPlGH.BitEncoding GraphCode where
  encode graph := GraphBits.encode (graph.vertices, graph.edges)
  decode bits := do
    let pair ← GraphBits.decode bits
    pure {vertices := pair.1, edges := pair.2}
  decode_encode := by
    intro graph
    simp only [GraphBits.decode_encode]
    cases graph
    rfl

/-- Rename an ordered pair of least-port roots by its positions in
the distinct-root dictionary. -/
def denseIsingPair
    (roots : List ℕ) (pair : ℕ × ℕ) : ℕ × ℕ :=
  (roots.idxOf pair.1, roots.idxOf pair.2)

/-- The graph code with one vertex per distinct strand root and one
edge per two crossing sites of each unordered pair. -/
noncomputable def numericIsingGraphCode
    (tables : List ℕ × List ℕ) : GraphCode :=
  let roots := distinctStrandRootNames tables
  { vertices := roots.length
    edges := (sparseIsingEdgeRows tables).map
      (denseIsingPair roots) }

noncomputable def denseIsingPairProgram :
    Program (List ℕ × (ℕ × ℕ)) (ℕ × ℕ) Client NN := by
  let roots : Program _ _ Client L := projectFirst L NN
  let pair : Program _ _ Client NN := projectSecond L NN
  let first := (projectFirst N N).comp pair
  let second := (projectSecond N N).comp pair
  exact ((firstIndexFramedList N).comp
      (first.fanout roots)).fanout
    ((firstIndexFramedList N).comp
      (second.fanout roots))

/-- Running `denseIsingPairProgram` on `(roots, pair)` returns `denseIsingPair roots pair`. -/
@[simp] theorem denseIsingPairProgram_run
    (roots : List ℕ) (pair : ℕ × ℕ) :
    denseIsingPairProgram.run (roots, pair) =
      denseIsingPair roots pair := by
  simp [denseIsingPairProgram, denseIsingPair]

/-- Standard TM2 renumbering of every sparse edge occurrence. -/
noncomputable def denseIsingEdgeRowsProgram :
    Program (List ℕ × List ℕ) (List (ℕ × ℕ)) Tables Row :=
  (retainedWordRow denseIsingPairProgram).comp
    (distinctStrandRootNamesProgram.fanout
      sparseIsingEdgeRowsProgram)

/-- Running `denseIsingEdgeRowsProgram` on `tables` returns `(sparseIsingEdgeRows tables).map
    (denseIsingPair (distinctStrandRootNames tables))`. -/
@[simp] theorem denseIsingEdgeRowsProgram_run
    (tables : List ℕ × List ℕ) :
    denseIsingEdgeRowsProgram.run tables =
      (sparseIsingEdgeRows tables).map
        (denseIsingPair (distinctStrandRootNames tables)) := by
  simp [denseIsingEdgeRowsProgram]

noncomputable def numericIsingGraphPayloadProgram :
    Program (List ℕ × List ℕ) (ℕ × List (ℕ × ℕ))
      Tables GraphBits :=
  ((framedListLengthUnary N).comp
      distinctStrandRootNamesProgram).fanout
    denseIsingEdgeRowsProgram

/-- The Ising graph payload is the number of distinct strand roots with the dense Ising edges. -/
@[simp] theorem numericIsingGraphPayloadProgram_run
    (tables : List ℕ × List ℕ) :
    numericIsingGraphPayloadProgram.run tables =
      ((distinctStrandRootNames tables).length,
        (sparseIsingEdgeRows tables).map
          (denseIsingPair (distinctStrandRootNames tables))) := by
  simp [numericIsingGraphPayloadProgram]

/-- Standard TM2 numeric graph-code printer with unary vertex count. -/
noncomputable def numericIsingGraphCodeProgram :
    Program (List ℕ × List ℕ) GraphCode
      Tables isingGraphNumericEncoding where
  run := numericIsingGraphCode
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := numericIsingGraphCode)
      (raw := numericIsingGraphPayloadProgram.outputSize)
    · intro _; rfl
    · intro tables
      rw [numericIsingGraphPayloadProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := numericIsingGraphCode)
      (raw := numericIsingGraphPayloadProgram.polytime)
    · intro _; rfl
    · intro tables
      rw [numericIsingGraphPayloadProgram_run]
      rfl

/-- Running `numericIsingGraphCodeProgram` on `tables` returns `numericIsingGraphCode tables`. -/
@[simp] theorem numericIsingGraphCodeProgram_run
    (tables : List ℕ × List ℕ) :
    numericIsingGraphCodeProgram.run tables =
      numericIsingGraphCode tables := rfl

end SymPlGH.Medial
