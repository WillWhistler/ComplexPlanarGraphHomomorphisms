module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFourthDifferencePointDegreePacket
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid ordered graph endpoint markers

The source graph is a framed list of ordered endpoint pairs. A vertex
receives one unit marker for every matching first endpoint and one for
every matching second endpoint, in edge order. A loop contributes two
markers in the same edge block. This is the unary degree input to the
paid point-field gauge packet.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticFourthDifferenceGraphDegreeMarkers := natBitEncoding
abbrev LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers := listBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers
abbrev Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers := prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers N_presentedQuadraticFourthDifferenceGraphDegreeMarkers
abbrev PresentedQuadraticFourthDifferenceGraphDegreeMarkers.LU := listBitEncoding unitBitEncoding
open PresentedQuadraticFourthDifferenceGraphDegreeMarkers

/-- One marker for each endpoint of the edge equal to the vertex. -/
def fourthDifferenceEdgeEndpointMarkers
    (vertex : ℕ) (edge : ℕ × ℕ) : List Unit :=
  (if edge.1 = vertex then [()] else []) ++
    (if edge.2 = vertex then [()] else [])

/-- One marker for each edge endpoint at the vertex. -/
def fourthDifferenceVertexDegreeMarkers
    (vertex : ℕ) (edges : List (ℕ × ℕ)) : List Unit :=
  (edges.map (fourthDifferenceEdgeEndpointMarkers vertex)).flatten

/-- Every source edge keeps its two ordered endpoint tests. -/
noncomputable def fourthDifferenceEdgeEndpointMarkersProgram :
    Program (ℕ × (ℕ × ℕ)) (List Unit)
      (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers) LU := by
  let Input := prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers
  let vertex : Program _ ℕ Input N_presentedQuadraticFourthDifferenceGraphDegreeMarkers :=
    projectFirst N_presentedQuadraticFourthDifferenceGraphDegreeMarkers Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers
  let edge : Program _ (ℕ × ℕ) Input Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers :=
    projectSecond N_presentedQuadraticFourthDifferenceGraphDegreeMarkers Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers
  let first : Program _ ℕ Input N_presentedQuadraticFourthDifferenceGraphDegreeMarkers :=
    (projectFirst N_presentedQuadraticFourthDifferenceGraphDegreeMarkers N_presentedQuadraticFourthDifferenceGraphDegreeMarkers).comp edge
  let second : Program _ ℕ Input N_presentedQuadraticFourthDifferenceGraphDegreeMarkers :=
    (projectSecond N_presentedQuadraticFourthDifferenceGraphDegreeMarkers N_presentedQuadraticFourthDifferenceGraphDegreeMarkers).comp edge
  let firstTest : Program _ Bool Input boolBitEncoding :=
    equal.comp (first.fanout vertex)
  let secondTest : Program _ Bool Input boolBitEncoding :=
    equal.comp (second.fanout vertex)
  let singleton : Program _ (List Unit) Input LU :=
    constant Input LU [()]
  let empty : Program _ (List Unit) Input LU :=
    constant Input LU []
  let firstMarkers : Program _ (List Unit) Input LU :=
    (selectByBool LU).comp
      (firstTest.fanout (singleton.fanout empty))
  let secondMarkers : Program _ (List Unit) Input LU :=
    (selectByBool LU).comp
      (secondTest.fanout (singleton.fanout empty))
  exact (appendFramedList unitBitEncoding).comp
    (firstMarkers.fanout secondMarkers)

/-- `fourthDifferenceEdgeEndpointMarkersProgram` computes `fourthDifferenceEdgeEndpointMarkers`. -/
@[simp] theorem fourthDifferenceEdgeEndpointMarkersProgram_run
    (vertex : ℕ) (edge : ℕ × ℕ) :
    fourthDifferenceEdgeEndpointMarkersProgram.run
      (vertex, edge) =
        fourthDifferenceEdgeEndpointMarkers vertex edge := by
  simp [fourthDifferenceEdgeEndpointMarkersProgram,
    fourthDifferenceEdgeEndpointMarkers,
    equal_run]

/-- Source-paid complete degree marker list, preserving all edge
blocks and both incidences of every loop. -/
noncomputable def fourthDifferenceVertexDegreeMarkersProgram :
    Program (ℕ × List (ℕ × ℕ)) (List Unit)
      (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers)) LU :=
  (flattenFramedList unitBitEncoding).comp
    (retainedWordRow
      fourthDifferenceEdgeEndpointMarkersProgram)

/-- The degree markers program lists one marker per edge end at the vertex. -/
@[simp] theorem fourthDifferenceVertexDegreeMarkersProgram_run
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    fourthDifferenceVertexDegreeMarkersProgram.run
      (vertex, edges) =
        fourthDifferenceVertexDegreeMarkers vertex edges := by
  simp [fourthDifferenceVertexDegreeMarkersProgram,
    fourthDifferenceVertexDegreeMarkers]

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- A point-field packet reads a framed graph edge list and the
physical vertex whose incident endpoints supply its gauge exponent.
The fixed palette point and its field values are construction-time
parameters. -/
noncomputable def pointGraphVertexPacketProgram
    {d : ℕ} (P : Presentation d)
    (point : G) (baseScalar pointGauge : P.K) :
    Program
      (ℕ × (List ℕ × (ℕ × List (ℕ × ℕ))))
      (FixedProductLocalQuadraticPacket P)
      (prodBitEncoding unaryNatBitEncoding
        (prodBitEncoding LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers
          (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers))))
      (fixedProductLocalQuadraticPacketEncoding P) := by
  let Input :=
    prodBitEncoding unaryNatBitEncoding
      (prodBitEncoding LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers
        (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers)))
  let Rest := prodBitEncoding LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers
    (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers))
  let width : Program _ ℕ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rest
  let data : Program _
      (List ℕ × (ℕ × List (ℕ × ℕ))) Input Rest :=
    projectSecond unaryNatBitEncoding Rest
  let scope : Program _ (List ℕ) Input LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers :=
    (projectFirst LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers
      (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers))).comp data
  let indexedEdges : Program _
      (ℕ × List (ℕ × ℕ)) Input
      (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers)) :=
    (projectSecond LN_presentedQuadraticFourthDifferenceGraphDegreeMarkers
      (prodBitEncoding N_presentedQuadraticFourthDifferenceGraphDegreeMarkers (listBitEncoding Pair_presentedQuadraticFourthDifferenceGraphDegreeMarkers))).comp data
  let markers : Program _ (List Unit) Input LU :=
    fourthDifferenceVertexDegreeMarkersProgram.comp
      indexedEdges
  exact (C.pointDegreeScopedPacketProgram P point
    baseScalar pointGauge).comp
      (width.fanout (scope.fanout markers))

/-- The vertex packet program computes the point degree packet of a vertex. -/
@[simp] theorem pointGraphVertexPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (point : G) (baseScalar pointGauge : P.K)
    (width : ℕ) (scope : List ℕ)
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    (C.pointGraphVertexPacketProgram P point
      baseScalar pointGauge).run
        (width, (scope, (vertex, edges))) =
    (C.pointDegreeScopedPacketProgram P point
      baseScalar pointGauge).run
        (width, (scope,
          fourthDifferenceVertexDegreeMarkers vertex edges)) := by
  simp [pointGraphVertexPacketProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
