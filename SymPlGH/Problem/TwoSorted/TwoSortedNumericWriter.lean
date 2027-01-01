module

public import SymPlGH.Problem.TwoSorted.TwoSortedRootPin
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed numeric two-shore graph conversion

The source record gives both shore sizes in unary and an ordered list
of binary endpoint pairs. The output graph has their sum as its unary
vertex count and shifts every right endpoint by the left count.
The ordinary public graph conversion uses exactly this arithmetic.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

noncomputable section

abbrev U_twoSortedNumericWriter := SymPlGH.unaryNatBitEncoding
abbrev TwoSortedNumericWriter.N := SymPlGH.natBitEncoding
open TwoSortedNumericWriter
abbrev TwoSortedNumericWriter.NN := SymPlGH.prodBitEncoding N N
abbrev TwoSortedNumericWriter.LNN := SymPlGH.listBitEncoding NN
abbrev TwoSortedNumericWriter.SourceBits :=
  SymPlGH.prodBitEncoding U_twoSortedNumericWriter
    (SymPlGH.prodBitEncoding U_twoSortedNumericWriter LNN)
abbrev TwoSortedNumericWriter.TargetBits := SymPlGH.prodBitEncoding U_twoSortedNumericWriter LNN

/-- One ordered bipartite edge becomes an ordinary edge after shifting
only its right endpoint. -/
def shiftRightEndpoint (offset : ℕ)
    (edge : ℕ × ℕ) : ℕ × ℕ :=
  (edge.1, offset + edge.2)

/-- The ordinary numeric code of a two-shore code: the right vertices are numbered after the left
    ones. -/
def numericOrdinaryCode
    (input : ℕ × (ℕ × List (ℕ × ℕ))) :
    ℕ × List (ℕ × ℕ) :=
  (input.1 + input.2.1,
    input.2.2.map (shiftRightEndpoint input.1))

/-- The standard TM2 circuit for one shifted endpoint pair. -/
def shiftRightEndpointProgram :
    Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ)
      (SymPlGH.prodBitEncoding N NN) NN := by
  let I := SymPlGH.prodBitEncoding N NN
  let offset : Program _ ℕ I N := projectFirst N NN
  let edge : Program _ (ℕ × ℕ) I NN := projectSecond N NN
  let first : Program _ ℕ I N :=
    (projectFirst N N).comp edge
  let second : Program _ ℕ I N :=
    (projectSecond N N).comp edge
  let shifted : Program _ ℕ I N :=
    add.comp (offset.fanout second)
  exact (first.fanout shifted).transport
    (fun input => shiftRightEndpoint input.1 input.2)
    (fun _ => rfl)

/-- Running `shiftRightEndpointProgram` on `(offset, edge)` returns `shiftRightEndpoint offset
    edge`. -/
@[simp] theorem shiftRightEndpointProgram_run
    (offset : ℕ) (edge : ℕ × ℕ) :
    shiftRightEndpointProgram.run (offset, edge) =
      shiftRightEndpoint offset edge := rfl

/-- The complete numeric conversion retains the left count while
scanning the edge row and emits the exact ordinary graph record. -/
def numericOrdinaryCodeProgram :
    Program (ℕ × (ℕ × List (ℕ × ℕ)))
      (ℕ × List (ℕ × ℕ)) SourceBits TargetBits := by
  let tail : Program _ (ℕ × List (ℕ × ℕ)) SourceBits
      (SymPlGH.prodBitEncoding U_twoSortedNumericWriter LNN) :=
    projectSecond U_twoSortedNumericWriter (SymPlGH.prodBitEncoding U_twoSortedNumericWriter LNN)
  let left : Program _ ℕ SourceBits U_twoSortedNumericWriter :=
    projectFirst U_twoSortedNumericWriter (SymPlGH.prodBitEncoding U_twoSortedNumericWriter LNN)
  let right : Program _ ℕ SourceBits U_twoSortedNumericWriter :=
    (projectFirst U_twoSortedNumericWriter LNN).comp tail
  let edges : Program _ (List (ℕ × ℕ)) SourceBits LNN :=
    (projectSecond U_twoSortedNumericWriter LNN).comp tail
  let total : Program _ ℕ SourceBits U_twoSortedNumericWriter :=
    addUnary.comp (left.fanout right)
  let shifted : Program _ (List (ℕ × ℕ)) SourceBits LNN :=
    (retainedWordRow shiftRightEndpointProgram).comp
      ((unaryToBinary.comp left).fanout edges)
  exact (total.fanout shifted).transport
    numericOrdinaryCode (by
      rintro ⟨leftCount, rightCount, edgeList⟩
      simp [numericOrdinaryCode, total, shifted, left, right,
        tail, edges, retainedWordRow_run,
        shiftRightEndpoint])

/-- Running `numericOrdinaryCodeProgram` on `input` returns `numericOrdinaryCode input`. -/
@[simp] theorem numericOrdinaryCodeProgram_run
    (input : ℕ × (ℕ × List (ℕ × ℕ))) :
    numericOrdinaryCodeProgram.run input =
      numericOrdinaryCode input := rfl

/-- The numeric program computes the graph field conversion used by
the official two-sorted-to-ordinary embedding. -/
theorem numericOrdinaryCode_eq_toOrdinaryCode
    (graph : GraphCode) :
    numericOrdinaryCode
        (graph.leftVertices, (graph.rightVertices, graph.edges)) =
      (graph.toOrdinaryCode.vertices,
        graph.toOrdinaryCode.edges) := by
  rfl

/-- The numeric source record, with its two unary shore counts, as a
proof-carrying graph-code bit encoding. -/
def graphNumericEncoding : SymPlGH.BitEncoding GraphCode where
  encode graph := SourceBits.encode
    (graph.leftVertices, (graph.rightVertices, graph.edges))
  decode bits := do
    let payload ← SourceBits.decode bits
    pure {
      leftVertices := payload.1
      rightVertices := payload.2.1
      edges := payload.2.2 }
  decode_encode := by
    intro graph
    simp only [SourceBits.decode_encode]
    cases graph
    rfl

/-- The corresponding numeric ordinary graph-code bits. -/
def ordinaryGraphNumericEncoding :
    SymPlGH.BitEncoding PlanarCounting.Statement.GraphCode where
  encode graph := TargetBits.encode
    (graph.vertices, graph.edges)
  decode bits := do
    let payload ← TargetBits.decode bits
    pure {vertices := payload.1, edges := payload.2}
  decode_encode := by
    intro graph
    simp only [TargetBits.decode_encode]
    cases graph
    rfl

/-- The numeric circuit as a program on the two graph-code types. -/
def GraphCode.toOrdinaryNumericProgram :
    Program GraphCode PlanarCounting.Statement.GraphCode
      graphNumericEncoding ordinaryGraphNumericEncoding where
  run := GraphCode.toOrdinaryCode
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.toOrdinaryCode)
      (raw := numericOrdinaryCodeProgram.outputSize)
    · intro _; rfl
    · intro graph
      rw [numericOrdinaryCodeProgram_run]
      exact congrArg TargetBits.encode
        (numericOrdinaryCode_eq_toOrdinaryCode graph)
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.toOrdinaryCode)
      (raw := numericOrdinaryCodeProgram.polytime)
    · intro _; rfl
    · intro graph
      rw [numericOrdinaryCodeProgram_run]
      exact congrArg TargetBits.encode
        (numericOrdinaryCode_eq_toOrdinaryCode graph)

/-- Running `GraphCode.toOrdinaryNumericProgram` on `graph` returns `graph.toOrdinaryCode`. -/
@[simp] theorem GraphCode.toOrdinaryNumericProgram_run
    (graph : GraphCode) :
    GraphCode.toOrdinaryNumericProgram.run graph =
      graph.toOrdinaryCode := rfl

end
end SymPlGH.TwoSorted
