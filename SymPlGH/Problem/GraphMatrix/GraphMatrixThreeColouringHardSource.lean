module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixStarTestGeneral
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntSharpAnchor
public import SymPlGH.Problem.Planar.PlanarThreeColouringsHalfMatrixFactorBridge
public import SymPlGH.Bridge.PottsCanonicalGraphZeroTemperature
public import SymPlGH.Bridge.PottsDirectRecovery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# A concrete three-colouring graph-matrix hardness source

The checked Hunt planarizer and the source-paid canonical orbit-graph
writer give a fixed rational graph-matrix interaction whose value is
the planar three-colouring count. The target interaction has one
support block. A connectedness certificate for the printed *graph*
is an explicit hypothesis here; the plane-map certificate
establishes connectedness of the dart map, not of the graph in the
sense of `GraphMatrix.EdgeConnected`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured
open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
open SymPlGH.Problem.NumberedThreeColouringHuntCompleteAnchorBridge
open SymPlGH.Problem.PlanarThreeColouringsHalfMatrixFactorBridge
open SymPlGH.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram

/-- The proper three-colouring interaction over the rational field. -/
def threeColouringMatrix : Fin 3 → Fin 3 → ℚ :=
  fun first second => if first = second then 0 else 1

/-- Every certified plane map contains a rotation orbit and hence the
printed orbit graph declares at least one vertex. -/
theorem pottsCanonicalGraph_positive (input : PlanarPottsInput) :
    0 < (pottsCanonicalGraphCheckedCodeProgram.run input).val.variableCount := by
  rw [pottsCanonicalGraphCheckedCodeProgram_run,
    pottsCanonicalGraphCheckedCode_eq_ofEdges]
  change 0 < planarPottsCanonicalVertexCount input
  let dart : Fin input.val.dartCount := ⟨0, input.property.2.1⟩
  have h := (canonicalOrbitIndex
    (input.val.rotationPermutation input.property.1) dart).isLt
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) h

/-- Add the proof-erased positive-vertex certificate to the printed
checked graph. -/
noncomputable def pottsPositiveGraphCode
    (input : PlanarPottsInput) : PositiveCode :=
  ⟨pottsCanonicalGraphCheckedCodeProgram.run input,
    pottsCanonicalGraph_positive input⟩

/-- Precise remaining graph-connectivity statement needed to place
all printed planar-map graphs in `ConnectedPositiveCode`. -/
def PottsPrintedGraphConnected : Prop :=
  ∀ input : PlanarPottsInput,
    EdgeConnected (positiveEdges (pottsPositiveGraphCode input))

/-- The certified connected graph code erases both certificates to
exactly the source-paid printed graph bytes. -/
noncomputable def pottsConnectedGraphCode
    (hconnected : PottsPrintedGraphConnected)
    (input : PlanarPottsInput) : ConnectedPositiveCode :=
  ⟨pottsPositiveGraphCode input, hconnected input⟩

/-- Fixed rational coordinate presentation used for exact graph
answers. Its palette field is immaterial to the graph-matrix oracle. -/
noncomputable abbrev threeColouringPresentation :=
  Potts.rationalPottsPresentation

/-- The checked map-to-graph writer gains proof-erased positivity and
graph-connectivity certificates without changing its physical bytes. -/
noncomputable def pottsConnectedGraphProgram
    (hconnected : PottsPrintedGraphConnected) :
    Program PlanarPottsInput ConnectedPositiveCode
      pottsInputBitEncoding connectedPositiveBitEncoding := by
  let positive : Program PlanarPottsInput PositiveCode
      pottsInputBitEncoding positiveBitEncoding :=
    pottsCanonicalGraphCheckedCodeProgram.certifyOutput
      (predicate := fun code : Code => 0 < code.val.variableCount)
      pottsCanonicalGraph_positive
  exact positive.certifyOutput
    (predicate := fun code : PositiveCode =>
      EdgeConnected (positiveEdges code)) hconnected

/-- `pottsConnectedGraphProgram` computes `pottsConnectedGraphCode`. -/
@[simp] theorem pottsConnectedGraphProgram_run
    (hconnected : PottsPrintedGraphConnected)
    (input : PlanarPottsInput) :
    (pottsConnectedGraphProgram hconnected).run input =
      pottsConnectedGraphCode hconnected input := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Standard-TM2 exact conversion of a rational integer-valued
graph answer back to the natural count. -/
noncomputable def rationalGraphCountRecoverProgram :
    Program (PlanarPottsInput × ℚ) ℕ
      (prodBitEncoding pottsInputBitEncoding
        threeColouringPresentation.bitEncoding) natBitEncoding := by
  let P := threeColouringPresentation
  let convert : Program ℚ ℕ P.bitEncoding natBitEncoding :=
    rationalNumeratorToNatural.comp
      (P.coordinateReadProgram (0 : Fin 1))
  exact convert.comp
    (projectSecond pottsInputBitEncoding
      P.bitEncoding)

/-- The recovery program reads the count as the numerator of the answer. -/
@[simp] theorem rationalGraphCountRecoverProgram_run
    (input : PlanarPottsInput) (answer : ℚ) :
    rationalGraphCountRecoverProgram.run (input, answer) =
      answer.num.toNat := by
  rfl

/-- The completed Hunt grid gives a concrete, costed, recoverable
positive-one-in-three-to-plane-map reduction. Its normalization factor
is handled by the exact recovery program. -/
noncomputable def positiveOneInThreeToPottsRecovery :
    ProgramRecovery PositiveOneInThreeHardness.targetEncoding
      pottsInputBitEncoding natBitEncoding natBitEncoding
      PositiveOneInThreeCNF.count planarThreeColouringCount := by
  let planarizer :=
    graphHuntPlanarizerProgram graphHuntFullJoinedMap_isPlane
  refine sourceCellFactorRecovery planarizer ?_
  intro formula
  let graph := fusedAnchorNumberedGraph formula
  have hwidth : 2 ≤ graph.vertexCount := by
    simp only [graph, fusedAnchorNumberedGraph_vertexCount]
    omega
  have hloop : graph.Loopless :=
    fusedAnchorNumberedGraph_loopless formula
  change planarThreeColouringCount
      ((graphHuntPlanarizerProgram
        graphHuntFullJoinedMap_isPlane).run graph) =
    graphCellPower.run graph * graph.count
  rw [graphHuntPlanarizerProgram_fusedAnchor_run]
  simpa only [graphCellPower_run] using
    graphHuntFullPlanarCount_eq_graphCount_unconditional
      graph hloop hwidth
      (graphHuntFullJoinedMap_isPlane graph (by omega))

/-- The same source-paid graph writer gives an unconditional exact
one-query reduction to the unrestricted rational graph-matrix oracle. -/
noncomputable def pottsThreeColouringToGraphRecovery :
    ProgramRecovery pottsInputBitEncoding bitEncoding
      natBitEncoding threeColouringPresentation.bitEncoding
      planarThreeColouringCount (value threeColouringMatrix) where
  transformProgram := pottsCanonicalGraphCheckedCodeProgram
  recoverProgram := rationalGraphCountRecoverProgram
  correct input := by
    let answer := value threeColouringMatrix
      (pottsCanonicalGraphCheckedCodeProgram.run input)
    have hrecover : rationalGraphCountRecoverProgram.run
        (input, answer) = answer.num.toNat :=
      rationalGraphCountRecoverProgram_run input answer
    have hvalue : answer = (planarThreeColouringCount input : ℚ) := by
      exact (planarThreeColouringCount_eq_printedGraphMatrix
        ℚ input).symm
    exact hrecover.trans (by rw [hvalue]; simp)

/-- A concrete fully costed hard source at the zero-diagonal
three-colouring interaction matrix, with no graph-connectedness
assumption. -/
def ThreeColouringGraphStructuredSharpPHard : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredFiniteQuery bitstringEncoding bitEncoding
      natBitEncoding threeColouringPresentation.bitEncoding
      problem.count (value threeColouringMatrix))

/-- Counting proper three-colourings of graphs is #P-hard under structured reductions. -/
theorem three_colouring_graph_structured_sharp_p_hard :
    ThreeColouringGraphStructuredSharpPHard := by
  intro problem
  obtain ⟨initial⟩ :=
    PositiveOneInThreeHardness.positive_one_in_three_sharp_p_complete problem
  let first := ProgramRecovery.ofParsimonious natBitEncoding initial
  let second := pottsThreeColouringToGraphRecovery.comp
    positiveOneInThreeToPottsRecovery
  let combined := second.comp first
  exact ⟨combined.toStructuredFiniteQuery (0 : ℚ)⟩

end SymPlGH.Problem.GraphMatrix
