module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockIndex
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Paid numeric cap of a four-corner XZZ block

A four-corner block is numbered with its four corners first. The cap
inserts its two exposed terminals before those vertices, places two
hubs after them, and appends four spokes and two terminal edges. This
module prints that literal endpoint list on standard TM2; the fixed
six-edge suffix does not depend on the block's internal graph.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuXZZCapNumericProgram.U := SymPlGH.unaryNatBitEncoding
open BooleanCSPCaiFuXZZCapNumericProgram
abbrev BooleanCSPCaiFuXZZCapNumericProgram.N := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZCapNumericProgram.NN := SymPlGH.prodBitEncoding N N
abbrev BooleanCSPCaiFuXZZCapNumericProgram.Row := SymPlGH.listBitEncoding NN
abbrev BooleanCSPCaiFuXZZCapNumericProgram.Payload := SymPlGH.prodBitEncoding U Row

/-- The unary vertex count pays for the two new terminal and two new
hub vertices. -/
def xzzCapNumericGraphEncoding : SymPlGH.BitEncoding GraphCode where
  encode graph := Payload.encode (graph.vertices, graph.edges)
  decode bits := do
    let fields ← Payload.decode bits
    pure { vertices := fields.1, edges := fields.2 }
  decode_encode := by
    intro graph
    simp only [Payload.decode_encode]
    cases graph
    rfl

/-- Shift both old endpoints by two positions for the new terminals. -/
def xzzCapShiftedEdge (edge : ℕ × ℕ) : ℕ × ℕ :=
  (edge.1 + 2, edge.2 + 2)

/-- Exact cap-edge suffix: top/bottom spoke at each end, followed by
the two terminal tracks. -/
def xzzCapSuffix (oldVertices : ℕ) : List (ℕ × ℕ) :=
  [(2, oldVertices + 2), (3, oldVertices + 3),
    (4, oldVertices + 2), (5, oldVertices + 3),
    (0, oldVertices + 2), (1, oldVertices + 3)]

/-- Total numeric cap operation on an ordered four-corner block code. -/
def xzzCapNumericGraphCode (old : GraphCode) : GraphCode :=
  { vertices := old.vertices + 4
    edges := old.edges.map xzzCapShiftedEdge ++ xzzCapSuffix old.vertices }

/-- Capping adds four vertices. -/
@[simp] theorem xzzCapNumericGraphCode_vertexCount (old : GraphCode) :
    (xzzCapNumericGraphCode old).vertices = old.vertices + 4 := rfl

/-- The capped graph code has six more edges than the old code. -/
@[simp] theorem xzzCapNumericGraphCode_edgeCount (old : GraphCode) :
    (xzzCapNumericGraphCode old).edges.length = old.edges.length + 6 := by
  simp [xzzCapNumericGraphCode, xzzCapSuffix]

noncomputable def xzzCapShiftedEdgeProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) NN NN := by
  let first := projectFirst N N
  let second := projectSecond N N
  let plusTwo (part : Program (ℕ × ℕ) ℕ NN N) :=
    add.comp (part.fanout (constant NN N 2))
  exact (plusTwo first).fanout (plusTwo second)

@[simp] theorem xzzCapShiftedEdgeProgram_run (edge : ℕ × ℕ) :
    xzzCapShiftedEdgeProgram.run edge = xzzCapShiftedEdge edge := by
  simp [xzzCapShiftedEdgeProgram, xzzCapShiftedEdge]

noncomputable def xzzCapSuffixProgram :
    Program ℕ (List (ℕ × ℕ)) U Row := by
  let old := unaryToBinary
  let top := add.comp (old.fanout (constant U N 2))
  let bottom := add.comp (old.fanout (constant U N 3))
  exact listFixedPrograms U NN
    [(constant U N 2).fanout top,
      (constant U N 3).fanout bottom,
      (constant U N 4).fanout top,
      (constant U N 5).fanout bottom,
      (constant U N 0).fanout top,
      (constant U N 1).fanout bottom]

@[simp] theorem xzzCapSuffixProgram_run (vertices : ℕ) :
    xzzCapSuffixProgram.run vertices = xzzCapSuffix vertices := by
  simp [xzzCapSuffixProgram, xzzCapSuffix]

noncomputable def xzzCapNumericPayloadProgram :
    Program (ℕ × List (ℕ × ℕ))
      (ℕ × List (ℕ × ℕ)) Payload Payload := by
  let count := projectFirst U Row
  let oldEdges := projectSecond U Row
  let newCount := addUnary.comp (count.fanout (constant Payload U 4))
  let shifted := (mapFramedList xzzCapShiftedEdgeProgram).comp oldEdges
  let suffix := xzzCapSuffixProgram.comp count
  let edges := (appendFramedList NN).comp (shifted.fanout suffix)
  exact newCount.fanout edges

@[simp] theorem xzzCapNumericPayloadProgram_run
    (vertices : ℕ) (edges : List (ℕ × ℕ)) :
    xzzCapNumericPayloadProgram.run (vertices, edges) =
      (vertices + 4, edges.map xzzCapShiftedEdge ++ xzzCapSuffix vertices) := by
  simp [xzzCapNumericPayloadProgram]

/-- A standard-TM2 program prints the complete capped graph code.
The source word pays linearly for all old vertices and edge frames. -/
noncomputable def xzzCapNumericGraphCodeProgram :
    Program GraphCode GraphCode
      xzzCapNumericGraphEncoding xzzCapNumericGraphEncoding where
  run := xzzCapNumericGraphCode
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun old : GraphCode => (old.vertices, old.edges))
      (function := xzzCapNumericGraphCode)
      (raw := xzzCapNumericPayloadProgram.outputSize)
    · intro _; rfl
    · intro old
      rw [xzzCapNumericPayloadProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun old : GraphCode => (old.vertices, old.edges))
      (function := xzzCapNumericGraphCode)
      (raw := xzzCapNumericPayloadProgram.polytime)
    · intro _; rfl
    · intro old
      rw [xzzCapNumericPayloadProgram_run]
      rfl

/-- The cap program computes the capped graph code. -/
@[simp] theorem xzzCapNumericGraphCodeProgram_run (old : GraphCode) :
    xzzCapNumericGraphCodeProgram.run old = xzzCapNumericGraphCode old := rfl

end SymPlGH.Bridge
