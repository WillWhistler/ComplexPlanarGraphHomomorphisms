module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntFullJoinFoldProgram
public import SymPlGH.Problem.Planar.PlanarPottsPublicWordSerializer
public import SymPlGH.Bridge.PottsTemperatureQueryMachine
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.EncodingTransport

/-!
# Conditional public planar Potts query compiler from the Hunt grid

The numeric Hunt grid writer prints an official Potts query word with
a source-paid standard-TM2 machine. A supplied `IsPlane` proof for the
joined map at widths at least two turns those bytes into a typed
`PlanarPottsInput` program. Width zero or one takes a fixed 64-dart
plane crossover as a total default because its cell forest is empty.
The global grid's plane certificate remains an explicit hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source
open NumberedThreeColouringHalfMatrixSchedule

set_option maxRecDepth 8192

abbrev N_numberedThreeColouringHuntPlanarizerProgram := natBitEncoding
abbrev NL_numberedThreeColouringHuntPlanarizerProgram := listBitEncoding N_numberedThreeColouringHuntPlanarizerProgram
abbrev Rows_numberedThreeColouringHuntPlanarizerProgram := prodBitEncoding NL_numberedThreeColouringHuntPlanarizerProgram NL_numberedThreeColouringHuntPlanarizerProgram
abbrev B_numberedThreeColouringHuntPlanarizerProgram := alphabetWordBitEncoding
noncomputable abbrev NumberedThreeColouringHuntPlanarizerProgram.G := numberedThreeColouringBitEncoding
open NumberedThreeColouringHuntPlanarizerProgram

noncomputable def graphHuntOutputRows :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) G Rows_numberedThreeColouringHuntPlanarizerProgram :=
  graphHuntFullJoinFoldProgram

noncomputable def graphHuntOutputRotation :
    Program NumberedThreeColouringGraph (List ℕ) G NL_numberedThreeColouringHuntPlanarizerProgram :=
  (projectFirst NL_numberedThreeColouringHuntPlanarizerProgram NL_numberedThreeColouringHuntPlanarizerProgram).comp graphHuntOutputRows

noncomputable def graphHuntOutputDartCount :
    Program NumberedThreeColouringGraph ℕ G N_numberedThreeColouringHuntPlanarizerProgram :=
  unaryToBinary.comp
    ((framedListLengthUnary N_numberedThreeColouringHuntPlanarizerProgram).comp graphHuntOutputRotation)

noncomputable def graphHuntOutputWholeTable :
    Program NumberedThreeColouringGraph (List ℕ) G NL_numberedThreeColouringHuntPlanarizerProgram :=
  (appendFramedList N_numberedThreeColouringHuntPlanarizerProgram).comp graphHuntOutputRows

/-- Source-paid public count and concatenated table word for the
Hunt grid's exact numeric join fold. -/
noncomputable def graphHuntGridPublicWordProgram :
    Program NumberedThreeColouringGraph
      (List Alphabet) G B_numberedThreeColouringHuntPlanarizerProgram :=
  publicFieldsWord.comp
    (graphHuntOutputDartCount.fanout graphHuntOutputWholeTable)

/-- The Hunt grid word program encodes the full join fold as a planar Potts input word. -/
@[simp] theorem graphHuntGridPublicWordProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntGridPublicWordProgram.run graph =
      let rows := graphHuntFullJoinFoldProgram.run graph
      encodePair encodeNat (encodeList encodeNat)
        (rows.1.length, rows.1 ++ rows.2) := by
  have happend (rows : List ℕ × List ℕ) :
      (appendFramedList N_numberedThreeColouringHuntPlanarizerProgram).run rows = rows.1 ++ rows.2 := by
    rcases rows with ⟨first, second⟩
    rfl
  simp [graphHuntGridPublicWordProgram,
    graphHuntOutputDartCount, graphHuntOutputWholeTable,
    graphHuntOutputRotation, graphHuntOutputRows,
    publicFieldsWord_run, happend]

/-- Exact official word, conditional only on a certificate for the
whole-grid map. -/
theorem graphHuntGridPublicWordProgram_official
    (graph : NumberedThreeColouringGraph)
    (hplane : (graphHuntFullJoinedMap graph).val.IsPlane) :
    graphHuntGridPublicWordProgram.run graph =
      encodePlanarPottsInput
        ⟨(graphHuntFullJoinedMap graph).val, hplane⟩ := by
  rw [graphHuntGridPublicWordProgram_run,
    graphHuntFullJoinFoldProgram_raw]
  simp [rawPottsTables, encodePlanarPottsInput]

noncomputable def graphHuntWidth :
    Program NumberedThreeColouringGraph ℕ G N_numberedThreeColouringHuntPlanarizerProgram :=
  unaryToBinary.comp
    ((projectFirst unaryNatBitEncoding (listBitEncoding N_numberedThreeColouringHuntPlanarizerProgram)).comp
      NumberedThreeColouringPublicParser.graphUnaryFieldsProgram)

@[simp] theorem graphHuntWidth_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntWidth.run graph = graph.vertexCount := by
  simp [graphHuntWidth]

/-- The physical lower-triangular schedule has at least one cell
exactly for graph widths greater than one. -/
noncomputable def graphHuntHasCells :
    Program NumberedThreeColouringGraph Bool G boolBitEncoding :=
  lessThan.comp
    ((constant G N_numberedThreeColouringHuntPlanarizerProgram 1).fanout graphHuntWidth)

@[simp] theorem graphHuntHasCells_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntHasCells.run graph = decide (1 < graph.vertexCount) := by
  simp [graphHuntHasCells]

/-- The fixed connected plane map for empty lower-triangular grids.
The small-width branch is a totality convention, not a count claim. -/
def huntEmptyGridDefault : PlanarPottsInput :=
  huntWeakCrossoverInput

/-- An all-input source-paid word printer. It selects the exact joined
grid word when cells exist and a fixed valid plane-map word otherwise. -/
noncomputable def graphHuntPlanarizerWordProgram :
    Program NumberedThreeColouringGraph
      (List Alphabet) G B_numberedThreeColouringHuntPlanarizerProgram :=
  (selectByBool B_numberedThreeColouringHuntPlanarizerProgram).comp
    (graphHuntHasCells.fanout
      (graphHuntGridPublicWordProgram.fanout
        (constant G B_numberedThreeColouringHuntPlanarizerProgram (encodePlanarPottsInput huntEmptyGridDefault))))

/-- The Hunt planarizer word program uses the Hunt grid word for at least two vertices and a fixed
    empty grid otherwise. -/
@[simp] theorem graphHuntPlanarizerWordProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntPlanarizerWordProgram.run graph =
      if 1 < graph.vertexCount then
        graphHuntGridPublicWordProgram.run graph
      else encodePlanarPottsInput huntEmptyGridDefault := by
  simp [graphHuntPlanarizerWordProgram]

/-- The exact typed output when the whole-grid plane certificate `hplane`
is supplied for every nonempty schedule. -/
noncomputable def graphHuntPlanarizerOutput
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (graph : NumberedThreeColouringGraph) :
    PlanarPottsInput :=
  if h : 1 < graph.vertexCount then
    ⟨(graphHuntFullJoinedMap graph).val, hplane graph h⟩
  else huntEmptyGridDefault

/-- Given planarity of every Hunt grid, the planarizer word program outputs the encoding of the
    official planar Potts instance of the graph. -/
theorem graphHuntPlanarizerWordProgram_official
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (graph : NumberedThreeColouringGraph) :
    graphHuntPlanarizerWordProgram.run graph =
      encodePlanarPottsInput
        (graphHuntPlanarizerOutput hplane graph) := by
  by_cases h : 1 < graph.vertexCount
  · rw [graphHuntPlanarizerWordProgram_run]
    simp only [ite_eq_left h]
    simp only [graphHuntPlanarizerOutput, dite_eq_left h]
    exact graphHuntGridPublicWordProgram_official graph (hplane graph h)
  · simp [graphHuntPlanarizerWordProgram_run,
      graphHuntPlanarizerOutput, h]

set_option maxHeartbeats 1100000 in
/-- A genuine standard-TM2 program into the challenge's typed planar
Potts source. Its implementation is the public word printer above;
the supplied map proof is erased from the output encoding. -/
noncomputable def graphHuntPlanarizerProgram
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane) :
    Program NumberedThreeColouringGraph PlanarPottsInput
      G pottsInputBitEncoding := by
  let raw := graphHuntPlanarizerWordProgram
  let output := graphHuntPlanarizerOutput hplane
  have hword (graph : NumberedThreeColouringGraph) :
      B_numberedThreeColouringHuntPlanarizerProgram.encode (raw.run graph) =
        pottsInputBitEncoding.encode (output graph) := by
    change B_numberedThreeColouringHuntPlanarizerProgram.encode (raw.run graph) =
      B_numberedThreeColouringHuntPlanarizerProgram.encode (encodePlanarPottsInput (output graph))
    rw [graphHuntPlanarizerWordProgram_official hplane graph]
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := output)
      (raw := raw.outputSize)
      (by intro _; rfl) hword
    polytime := PolytimeComputable.transport_encoding
      (inputMap := id) (function := output)
      (raw := raw.polytime)
      (by intro _; rfl) hword }

/-- The planarizer program computes the planar map. -/
@[simp] theorem graphHuntPlanarizerProgram_run
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (graph : NumberedThreeColouringGraph) :
    (graphHuntPlanarizerProgram hplane).run graph =
      graphHuntPlanarizerOutput hplane graph := rfl

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
