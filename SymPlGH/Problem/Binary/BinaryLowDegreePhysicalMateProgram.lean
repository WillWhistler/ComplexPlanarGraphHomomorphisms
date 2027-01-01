module

public import SymPlGH.Problem.Binary.BinaryLowDegreeLocalMateProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid physical local-mate lookup

For a numeric half-edge ID, first read its endpoint vertex from the
public edge list, then print that vertex's physical port row, then
apply the two-port reversal. The operations remain total on malformed
indices. Both ends of a loop are distinct IDs and are decoded through
their respective source/target fields.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalMateProgram := SymPlGH.natBitEncoding
abbrev BinaryLowDegreePhysicalMateProgram.NN := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram
open BinaryLowDegreePhysicalMateProgram
abbrev BinaryLowDegreePhysicalMateProgram.Edges := SymPlGH.listBitEncoding NN
abbrev Input_binaryLowDegreePhysicalMateProgram := SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalMateProgram
private abbrev Lookup := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalMateProgram Edges
abbrev LN_binaryLowDegreePhysicalMateProgram := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalMateProgram

/-- Total endpoint lookup for a physical half-edge ID. -/
def binaryLowDegreeNumericEndpoint
    (edges : List (ℕ × ℕ)) (port : ℕ) : ℕ :=
  if port < edges.length then
    (edges[port]?.getD (0, 0)).1
  else
    (edges[port - edges.length]?.getD (0, 0)).2

noncomputable def binaryLowDegreeEdgeCountProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram :=
  unaryToBinary.comp
    ((framedListLengthUnary NN).comp (projectFirst Edges N_binaryLowDegreePhysicalMateProgram))

@[simp] theorem binaryLowDegreeEdgeCountProgram_run
    (edges : List (ℕ × ℕ)) (port : ℕ) :
    binaryLowDegreeEdgeCountProgram.run (edges, port) = edges.length := by
  simp [binaryLowDegreeEdgeCountProgram]

/-- Standard-TM2 endpoint lookup from the public physical edge row.
The out-of-range default is zero, matching the total semantic map. -/
noncomputable def binaryLowDegreeNumericEndpointProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := by
  let edges : Program _ _ Input_binaryLowDegreePhysicalMateProgram Edges := projectFirst Edges N_binaryLowDegreePhysicalMateProgram
  let port : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := projectSecond Edges N_binaryLowDegreePhysicalMateProgram
  let count := binaryLowDegreeEdgeCountProgram
  let isSource : Program _ _ Input_binaryLowDegreePhysicalMateProgram SymPlGH.boolBitEncoding :=
    lessThan.comp (port.fanout count)
  let targetIndex : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram :=
    subtract.comp (port.fanout count)
  let sourceEdge : Program _ _ Input_binaryLowDegreePhysicalMateProgram NN :=
    (selectFramedListGetD NN (0, 0)).comp
      (port.fanout edges)
  let targetEdge : Program _ _ Input_binaryLowDegreePhysicalMateProgram NN :=
    (selectFramedListGetD NN (0, 0)).comp
      (targetIndex.fanout edges)
  let sourceVertex : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram :=
    (projectFirst N_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram).comp sourceEdge
  let targetVertex : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram :=
    (projectSecond N_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram).comp targetEdge
  exact (selectByBool N_binaryLowDegreePhysicalMateProgram).comp
    (isSource.fanout (sourceVertex.fanout targetVertex))

/-- Running `binaryLowDegreeNumericEndpointProgram` on `(edges, port)` returns
    `binaryLowDegreeNumericEndpoint edges port`. -/
@[simp] theorem binaryLowDegreeNumericEndpointProgram_run
    (edges : List (ℕ × ℕ)) (port : ℕ) :
    binaryLowDegreeNumericEndpointProgram.run (edges, port) =
      binaryLowDegreeNumericEndpoint edges port := by
  simp [binaryLowDegreeNumericEndpointProgram,
    binaryLowDegreeNumericEndpoint]

/-- The total local mate obtained from the endpoint's canonical
physical port row. -/
def binaryLowDegreeNumericPhysicalMate
    (edges : List (ℕ × ℕ)) (port : ℕ) : ℕ :=
  binaryLowDegreeNumericLocalMate port
    (binaryMixedNumericPhysicalPorts
      (binaryLowDegreeNumericEndpoint edges port) edges)

/-- Paid local matching on one physical half-edge ID. -/
noncomputable def binaryLowDegreeNumericPhysicalMateProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := by
  let edges : Program _ _ Input_binaryLowDegreePhysicalMateProgram Edges := projectFirst Edges N_binaryLowDegreePhysicalMateProgram
  let port : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := projectSecond Edges N_binaryLowDegreePhysicalMateProgram
  let vertex := binaryLowDegreeNumericEndpointProgram
  let row : Program _ _ Input_binaryLowDegreePhysicalMateProgram (SymPlGH.listBitEncoding N_binaryLowDegreePhysicalMateProgram) :=
    binaryMixedNumericPhysicalPortsProgram.comp
      (vertex.fanout edges)
  exact binaryLowDegreeNumericLocalMateProgram.comp
    (port.fanout row)

/-- Running `binaryLowDegreeNumericPhysicalMateProgram` on `(edges, port)` returns
    `binaryLowDegreeNumericPhysicalMate edges port`. -/
@[simp] theorem binaryLowDegreeNumericPhysicalMateProgram_run
    (edges : List (ℕ × ℕ)) (port : ℕ) :
    binaryLowDegreeNumericPhysicalMateProgram.run (edges, port) =
      binaryLowDegreeNumericPhysicalMate edges port := by
  simp [binaryLowDegreeNumericPhysicalMateProgram,
    binaryLowDegreeNumericPhysicalMate]

/-- Total physical edge involution on two numbered shores. -/
def binaryLowDegreeNumericEdgeMate
    (edges : List (ℕ × ℕ)) (port : ℕ) : ℕ :=
  if port < edges.length then edges.length + port
  else port - edges.length

/-- The polynomial-time program sending `(edges, port)` to `binaryLowDegreeNumericEdgeMate edges
    port`. -/
noncomputable def binaryLowDegreeNumericEdgeMateProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := by
  let port : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := projectSecond Edges N_binaryLowDegreePhysicalMateProgram
  let count := binaryLowDegreeEdgeCountProgram
  let isSource : Program _ _ Input_binaryLowDegreePhysicalMateProgram SymPlGH.boolBitEncoding :=
    lessThan.comp (port.fanout count)
  let sourcePartner : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram :=
    add.comp (count.fanout port)
  let targetPartner : Program _ _ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram :=
    subtract.comp (port.fanout count)
  exact (selectByBool N_binaryLowDegreePhysicalMateProgram).comp
    (isSource.fanout (sourcePartner.fanout targetPartner))

/-- Running `binaryLowDegreeNumericEdgeMateProgram` on `(edges, port)` returns
    `binaryLowDegreeNumericEdgeMate edges port`. -/
@[simp] theorem binaryLowDegreeNumericEdgeMateProgram_run
    (edges : List (ℕ × ℕ)) (port : ℕ) :
    binaryLowDegreeNumericEdgeMateProgram.run (edges, port) =
      binaryLowDegreeNumericEdgeMate edges port := by
  simp [binaryLowDegreeNumericEdgeMateProgram,
    binaryLowDegreeNumericEdgeMate]

/-- Numeric two-step successor: pass through a degree-two local
vertex when present, then cross the selected physical graph edge. -/
def binaryLowDegreeNumericSuccessor
    (edges : List (ℕ × ℕ)) (port : ℕ) : ℕ :=
  binaryLowDegreeNumericEdgeMate edges
    (binaryLowDegreeNumericPhysicalMate edges port)

/-- The polynomial-time program sending `(edges, port)` to `binaryLowDegreeNumericSuccessor edges
    port`. -/
noncomputable def binaryLowDegreeNumericSuccessorProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input_binaryLowDegreePhysicalMateProgram N_binaryLowDegreePhysicalMateProgram := by
  let edges : Program _ _ Input_binaryLowDegreePhysicalMateProgram Edges := projectFirst Edges N_binaryLowDegreePhysicalMateProgram
  let partner := binaryLowDegreeNumericPhysicalMateProgram
  exact binaryLowDegreeNumericEdgeMateProgram.comp
    (edges.fanout partner)

/-- Running `binaryLowDegreeNumericSuccessorProgram` on `(edges, port)` returns
    `binaryLowDegreeNumericSuccessor edges port`. -/
@[simp] theorem binaryLowDegreeNumericSuccessorProgram_run
    (edges : List (ℕ × ℕ)) (port : ℕ) :
    binaryLowDegreeNumericSuccessorProgram.run (edges, port) =
      binaryLowDegreeNumericSuccessor edges port := by
  simp [binaryLowDegreeNumericSuccessorProgram,
    binaryLowDegreeNumericSuccessor]

/-- The physical edge frames pay for two copies of the numeric
half-edge range, one per source end and one per target end. -/
noncomputable def binaryLowDegreeNumericPortRangeProgram :
    Program (List (ℕ × ℕ)) (List ℕ) Edges LN_binaryLowDegreePhysicalMateProgram := by
  let count := framedListLengthUnary NN
  exact unaryRange.comp (addUnary.comp (count.fanout count))

@[simp] theorem binaryLowDegreeNumericPortRangeProgram_run
    (edges : List (ℕ × ℕ)) :
    binaryLowDegreeNumericPortRangeProgram.run edges =
      List.range (2 * edges.length) := by
  simp [binaryLowDegreeNumericPortRangeProgram]
  congr 1
  omega

/-- Complete source-paid successor table over `2*|E|` physical
half-edge IDs. The standard TM2 prints each row entry by the paid
endpoint, physical port-row, local mate, and edge-mate programs. -/
noncomputable def binaryLowDegreeNumericSuccessorTableProgram :
    Program (List (ℕ × ℕ)) (List ℕ) Edges LN_binaryLowDegreePhysicalMateProgram :=
  (retainedWordRow binaryLowDegreeNumericSuccessorProgram).comp
    ((Program.identity Edges).fanout
      binaryLowDegreeNumericPortRangeProgram)

/-- The successor table program computes the successor table. -/
@[simp] theorem binaryLowDegreeNumericSuccessorTableProgram_run
    (edges : List (ℕ × ℕ)) :
    binaryLowDegreeNumericSuccessorTableProgram.run edges =
      (List.range (2 * edges.length)).map
        (binaryLowDegreeNumericSuccessor edges) := by
  simp [binaryLowDegreeNumericSuccessorTableProgram]

end SymPlGH.GHStatement
