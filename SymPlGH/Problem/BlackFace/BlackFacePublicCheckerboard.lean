module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardCorrect
public import SymPlGH.Problem.BlackFace.BlackFacePublicOccurrences
public import SymPlGH.Problem.Public.PublicComputedCheckerboard
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram

/-!
# Public checkerboard data for a marked two-sorted input

The public graph determines the numbered map. The source writer
reads that map through the paid rotation tables and computes the
checkerboard assignment on its physical darts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Medial
open PlanarCounting.Statement PlanarHom.PlanarityParitySolver

def publicCheckerboardMixedProgram : Program PlaneGraphInput PlanarHom.Complexity.MixedCode
    SymPlGH.GHStatement.publicInputBits.toFinEncoding PlanarHom.Complexity.MixedCode.encoding.toFinEncoding :=
  SymPlGH.GHStatement.publicMixedCode_fp.toLocalProgram _ (fun _ => rfl)

private theorem publicCheckerboardMixedProgram_run (input : PlaneGraphInput) :
    publicCheckerboardMixedProgram.run input = input.val.toPlanarHomMixedCode := rfl

/-- The exact standard-TM2 parity computation on the public
numbered plane map. -/
def publicFaceCheckerboardProgram : Program PlaneGraphInput (Bool × PlanarHom.PlanarityParitySolver.Assignment)
    SymPlGH.GHStatement.publicInputBits.toFinEncoding checkerboardSolutionBits :=
  numberedCheckerboardProgram.comp (arithmeticTablesProgram.comp publicCheckerboardMixedProgram)

/-- No embedding or checkerboard is encoded as part of the input.
The output describes the computed map of that public plane graph. -/
theorem publicFaceCheckerboardProgram_exact (input : PlaneGraphInput) :
    publicFaceCheckerboardProgram.run input =
      numberedCheckerboardProgram.run (numericCheckerboardTables (publicBoundaryDiscMap input)) := by
  rw [publicFaceCheckerboardProgram,Program.comp_run,Program.comp_run,publicCheckerboardMixedProgram_run]
  apply congrArg numberedCheckerboardProgram.run
  simpa only [SymPlGH.Problem.Potts.rawPottsTables,publicBoundaryDiscMap,GraphCode.computedMap,
    numericCheckerboardTables,SymPlGH.Algorithm.Pfaffian.numericSuccessorTable] using
    arithmeticTablesProgram_run_map input.val.toPlanarHomMixedCode
      (input.val.toPlanarHomMixedCode_valid (Classical.choose input.property))

/-- Extract the marked graph through the actual public decoder,
without changing its literal occurrence or field lists. -/
def fieldedFaceCheckerboardProgram {l r : ℕ} (P : Presentation l r) :
    Program (FieldedInput P) (Bool × PlanarHom.PlanarityParitySolver.Assignment) (fieldedInputBits P) checkerboardSolutionBits :=
  let ordinary : Program PlaneInput PlaneGraphInput publicInputBits SymPlGH.GHStatement.publicInputBits.toFinEncoding :=
    Program.ofPolytime _ _ PlaneInput.toOrdinaryInput PlaneInput.toOrdinaryBitized_polytime
  publicFaceCheckerboardProgram.comp (ordinary.comp (fieldedGraphProgram P))

/-- The marked source's actual program reads its original computed
two-shore map, with each literal edge occurrence kept. -/
theorem fieldedFaceCheckerboardProgram_exact {l r : ℕ} (P : Presentation l r) (input : FieldedInput P) :
    (fieldedFaceCheckerboardProgram P).run input =
      numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input.graph)) := by
  unfold fieldedFaceCheckerboardProgram
  simp only [Program.comp_run]
  exact publicFaceCheckerboardProgram_exact input.graph.toOrdinaryInput

set_option maxHeartbeats 400000 in
/-- The actual public program succeeds on every checked even-degree
plane input, including graphs without edge constraints. -/
theorem publicFaceCheckerboardProgram_succeeds_of_even (input : PlaneGraphInput)
    (evenDegree : SymPlGH.GHStatement.GraphCode.EvenDegree input.val (Classical.choose input.property)) :
    (publicFaceCheckerboardProgram.run input).1 = true := by
  let h := Classical.choose input.property
  let plane := Classical.choose_spec input.property
  let map := input.val.computedMap h
  let mapPlane := input.val.computedMap_isPlanar h plane
  have certificate : ∃ potential : Fin map.dartCount → ZMod 2,
      potential ∈ map.modTwoFaceSubmodule mapPlane.1 ∧ map.modTwoDelta potential = 1 :=
    input.val.computedMap_exists_checkerboard h plane evenDegree
  obtain ⟨potential,faces,paired⟩ := certificate
  have computed := numberedCheckerboardProgram_succeeds_of_potential map mapPlane.1 potential faces paired
  exact (congrArg Prod.fst (publicFaceCheckerboardProgram_exact input)).trans computed

/-- Field placements do not affect the success certificate on the
public graph's ordinary even-degree rotation. -/
theorem fieldedFaceCheckerboardProgram_succeeds_of_even {l r : ℕ} (P : Presentation l r)
    (input : FieldedInput P)
    (evenDegree : SymPlGH.GHStatement.GraphCode.EvenDegree input.graph.toOrdinaryInput.val
      (Classical.choose input.graph.toOrdinaryInput.property)) :
    ((fieldedFaceCheckerboardProgram P).run input).1 = true := by
  rw [fieldedFaceCheckerboardProgram_exact,← publicFaceCheckerboardProgram_exact input.graph.toOrdinaryInput]
  exact publicFaceCheckerboardProgram_succeeds_of_even input.graph.toOrdinaryInput evenDegree

end SymPlGH.Record
