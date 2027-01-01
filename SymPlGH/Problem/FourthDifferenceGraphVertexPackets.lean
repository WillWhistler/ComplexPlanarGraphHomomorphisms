module

public import SymPlGH.Problem.FixedProductQuadraticGraphPacketProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticFourthDifferenceCosetDegreePacket
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Paid ordered vertex packets for the fourth-difference gauge

The graph's unary-paid vertex count enumerates every vertex, including
isolated ones. For each vertex the machine prints its fixed-product
coordinate block, scans the original ordered edge list, and supplies
one marker per incident endpoint to the paid coset-field degree
packet. A loop contributes two markers at the same vertex.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_fourthDifferenceGraphVertexPackets := SymPlGH.natBitEncoding
abbrev U_fourthDifferenceGraphVertexPackets := SymPlGH.unaryNatBitEncoding
abbrev LN_fourthDifferenceGraphVertexPackets := SymPlGH.listBitEncoding N_fourthDifferenceGraphVertexPackets
abbrev Pair_fourthDifferenceGraphVertexPackets := SymPlGH.prodBitEncoding N_fourthDifferenceGraphVertexPackets N_fourthDifferenceGraphVertexPackets
abbrev Edges_fourthDifferenceGraphVertexPackets := SymPlGH.listBitEncoding Pair_fourthDifferenceGraphVertexPackets
abbrev LU_fourthDifferenceGraphVertexPackets := SymPlGH.listBitEncoding unitBitEncoding

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- One physical vertex contributes its factor coordinates in the
fixed presentation order. -/
def fixedProductGraphVertexScope (vertex : ℕ) : List ℕ :=
  (List.range C.factorCount).map fun factor =>
    C.variableIndex vertex factor

/-- The vertex scope of a vertex has one entry per factor. -/
theorem fixedProductGraphVertexScope_length
    (vertex : ℕ) :
    ((fixedProductGraphVertexScope C) vertex).length =
      C.factorCount := by
  simp [fixedProductGraphVertexScope]

/-- The vertex scope entries are in range. -/
theorem fixedProductGraphVertexScope_lt
    (vertices : ℕ) (vertex : Fin vertices)
    (index : ℕ)
    (hindex : index ∈
      (fixedProductGraphVertexScope C) vertex.val) :
    index < vertices * C.factorCount := by
  obtain ⟨factor, hfactor, rfl⟩ :=
    List.mem_map.mp hindex
  exact C.variableIndex_lt vertices vertex
    ⟨factor, List.mem_range.mp hfactor⟩

/-- The printed vertex block reads exactly its source group colour
from the complete vertex-major coefficient word. -/
theorem fixedProductGraphVertexScope_encodedLabels
    {d vertices : ℕ} (basis : Fin d ≃ G)
    (assignment : Fin vertices → Fin d)
    (vertex : Fin vertices) :
    fixedProductScopeLabels
        (fixedProductGraphVertexScope C vertex.val)
        (C.encodeLabelWord basis
          (List.ofFn fun vertex => (assignment vertex).val)) =
      C.stateRow (basis (assignment vertex)) := by
  unfold fixedProductGraphVertexScope
    fixedProductScopeLabels
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map,
    FixedAffineProductPresentation.stateRow,
    List.ofFn_eq_map]
  apply List.map_congr_left
  intro factor _
  simpa only [Function.comp_apply, List.ofFn_eq_map] using
    C.encodeLabelWord_typed_getD basis assignment
      vertex factor

/-- The paid fixed-factor block scope from one physical vertex ID. -/
noncomputable def fixedProductGraphVertexScopeProgram :
    Program ℕ (List ℕ) N_fourthDifferenceGraphVertexPackets LN_fourthDifferenceGraphVertexPackets := by
  let factors : Program ℕ (List ℕ) N_fourthDifferenceGraphVertexPackets LN_fourthDifferenceGraphVertexPackets :=
    constant N_fourthDifferenceGraphVertexPackets LN_fourthDifferenceGraphVertexPackets (List.range C.factorCount)
  exact (retainedWordRow
    (affineProductVariableIndexProgram C.factorCount)).comp
      ((Program.identity N_fourthDifferenceGraphVertexPackets).fanout factors)

/-- Running `fixedProductGraphVertexScopeProgram` on `vertex` returns
    `(fixedProductGraphVertexScope C) vertex`. -/
@[simp] theorem fixedProductGraphVertexScopeProgram_run
    (vertex : ℕ) :
    (fixedProductGraphVertexScopeProgram C).run vertex =
      (fixedProductGraphVertexScope C) vertex := by
  simp [fixedProductGraphVertexScopeProgram,
    fixedProductGraphVertexScope,
    affineProductVariableIndexProgram_run,
    FixedAffineProductPresentation.variableIndex]

/-- A fixed local coset field produces one packet for every vertex.
The local support rows and both original q/B tables are palette data;
the input graph supplies only its dimensions and ordered edge row. -/
noncomputable def fixedProductGraphVertexPacketsProgram
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (baseScalar gaugeScalar : P.K)
    (basePhases gaugePhases : List P.K)
    (basePolar gaugePolar : List (List P.K)) :
    Program GraphCode
      (List (FixedProductLocalQuadraticPacket P))
      isingGraphNumericEncoding
      (listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P)) := by
  let Context := prodBitEncoding U_fourthDifferenceGraphVertexPackets Edges_fourthDifferenceGraphVertexPackets
  let Item := prodBitEncoding Context N_fourthDifferenceGraphVertexPackets
  let width : Program GraphCode ℕ
      isingGraphNumericEncoding U_fourthDifferenceGraphVertexPackets :=
    mulUnary.comp
      (numericIsingGraphVertexCountProgram.fanout
        (constant isingGraphNumericEncoding U_fourthDifferenceGraphVertexPackets C.factorCount))
  let edges : Program GraphCode (List (ℕ × ℕ))
      isingGraphNumericEncoding Edges_fourthDifferenceGraphVertexPackets :=
    numericIsingGraphEdgesProgram
  let vertices : Program GraphCode (List ℕ)
      isingGraphNumericEncoding LN_fourthDifferenceGraphVertexPackets :=
    unaryRange.comp numericIsingGraphVertexCountProgram
  let context : Program GraphCode
      (ℕ × List (ℕ × ℕ))
      isingGraphNumericEncoding Context :=
    width.fanout edges
  let itemContext : Program _ (ℕ × List (ℕ × ℕ))
      Item Context := projectFirst Context N_fourthDifferenceGraphVertexPackets
  let itemVertex : Program _ ℕ Item N_fourthDifferenceGraphVertexPackets :=
    projectSecond Context N_fourthDifferenceGraphVertexPackets
  let itemWidth : Program _ ℕ Item U_fourthDifferenceGraphVertexPackets :=
    (projectFirst U_fourthDifferenceGraphVertexPackets Edges_fourthDifferenceGraphVertexPackets).comp itemContext
  let itemEdges : Program _ (List (ℕ × ℕ))
      Item Edges_fourthDifferenceGraphVertexPackets :=
    (projectSecond U_fourthDifferenceGraphVertexPackets Edges_fourthDifferenceGraphVertexPackets).comp itemContext
  let itemScope : Program _ (List ℕ) Item LN_fourthDifferenceGraphVertexPackets :=
    (fixedProductGraphVertexScopeProgram C).comp itemVertex
  let itemMarkers : Program _ (List Unit) Item LU_fourthDifferenceGraphVertexPackets :=
    fourthDifferenceVertexDegreeMarkersProgram.comp
      (itemVertex.fanout itemEdges)
  let item : Program _
      (FixedProductLocalQuadraticPacket P)
      Item (fixedProductLocalQuadraticPacketEncoding P) :=
    (C.cosetDegreeScopedPacketProgram P rows
      baseScalar gaugeScalar basePhases gaugePhases
      basePolar gaugePolar).comp
        (itemWidth.fanout
          (itemScope.fanout itemMarkers))
  exact (retainedWordRow item).comp
    (context.fanout vertices)

/-- The vertex packets program writes one local packet per vertex. -/
@[simp] theorem fixedProductGraphVertexPacketsProgram_run
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (baseScalar gaugeScalar : P.K)
    (basePhases gaugePhases : List P.K)
    (basePolar gaugePolar : List (List P.K))
    (graph : GraphCode) :
    ((fixedProductGraphVertexPacketsProgram C) P rows
      baseScalar gaugeScalar basePhases gaugePhases
      basePolar gaugePolar).run graph =
    (List.range graph.vertices).map fun vertex =>
      (C.cosetDegreeScopedPacketProgram P rows
        baseScalar gaugeScalar basePhases gaugePhases
        basePolar gaugePolar).run
          (graph.vertices * C.factorCount,
            ((fixedProductGraphVertexScope C) vertex,
              fourthDifferenceVertexDegreeMarkers
                vertex graph.edges)) := by
  simp [fixedProductGraphVertexPacketsProgram]

end SymPlGH.Medial
