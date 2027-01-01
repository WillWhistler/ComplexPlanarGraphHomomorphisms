module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PowerSampleQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramCoordinateOrbitProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramReadoutProgram

/-!
# Paid batches of four-port transfer samples and coordinates

The source's unary count controls a standard list-range machine.
Both the original-palette physical queries and their original-field
Cayley–Hamilton coordinate pairs are printed in the same order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable (P : Presentation 2)

def fourSampleCountSuccessor : Program ℕ ℕ
    unaryNatBitEncoding unaryNatBitEncoding :=
  (framedListLengthUnary unitBitEncoding).comp
    ((appendFramedList unitBitEncoding).comp
      (unaryMarkers.fanout
        (constant unaryNatBitEncoding (listBitEncoding unitBitEncoding) [()])))

@[simp] theorem fourSampleCountSuccessor_run (n : ℕ) :
    fourSampleCountSuccessor.run n = n + 1 := by
  simp [fourSampleCountSuccessor, unaryMarkers]

/-- The original-field coordinate pair for a sample index capped by
the actual four-port marked-row count. -/
def caiFuFourPowerSampleCoordinatesProgram
    (A : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]) × ℕ)
      (P.K × P.K)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend []
          [caiFuFourTableSignature caiFuRightEQFourTable]))
        natBitEncoding)
      (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P)) := by
  let sourceBits := planeInputBitEncoding (P.extend []
    [caiFuFourTableSignature caiFuRightEQFourTable])
  let sourceInput := projectFirst sourceBits natBitEncoding
  let index := projectSecond sourceBits natBitEncoding
  let degree := (caiFuVirtualRightEQFourDegreeProgram P).comp sourceInput
  let markers := caiFuRightDiagonalMarkerProgram.comp (degree.fanout index)
  let coordinates := (caiFuGramCoordinateOrbitProgram P A).comp markers
  let V := (presentation_value_encoding_adapters P).toStatementProgram
  exact (V.parallel V).comp coordinates

/-- The power sample program returns the identity and Gram coefficients of sample `i`. -/
theorem caiFuFourPowerSampleCoordinatesProgram_exact
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
    (i : Fin (caiFuFourMarkedDegree P input.val + 1)) :
    (caiFuFourPowerSampleCoordinatesProgram P A).run (input, i.val) =
      (binaryGramSampleIdentityCoefficient A i,
        binaryGramSampleGramCoefficient A i) := by
  simp only [caiFuFourPowerSampleCoordinatesProgram,
    Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    caiFuVirtualRightEQFourDegreeProgram_run,
    caiFuRightDiagonalMarkerProgram_run (Nat.le_of_lt_succ i.isLt),
    caiFuGramCoordinateOrbitProgram_exact, List.length_replicate,
    binaryGramSampleIdentityCoefficient, binaryGramSampleGramCoefficient]
  rfl

/-- All `m+1` original-field coordinate rows in increasing physical
copy order, with the count sourced from the input's right rows. -/
def caiFuFourPowerSampleCoordinateRowsProgram
    (A : Matrix (Fin 2) (Fin 2) P.K) :
    Program (PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
      (List (P.K × P.K))
      (planeInputBitEncoding (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]))
      (listBitEncoding
        (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P))) := by
  let sourceBits := planeInputBitEncoding (P.extend []
    [caiFuFourTableSignature caiFuRightEQFourTable])
  let count := (fourSampleCountSuccessor).comp
    (caiFuVirtualRightEQFourDegreeProgram P)
  let indices := unaryRange.comp count
  exact (retainedWordRow (caiFuFourPowerSampleCoordinatesProgram P A)).comp
    ((Program.identity sourceBits).fanout indices)

/-- The four-power sample program computes the coordinate rows of the samples. -/
theorem caiFuFourPowerSampleCoordinateRowsProgram_exact
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    (caiFuFourPowerSampleCoordinateRowsProgram P A).run input =
      List.ofFn (fun i : Fin (caiFuFourMarkedDegree P input.val + 1) =>
        (binaryGramSampleIdentityCoefficient A i,
          binaryGramSampleGramCoefficient A i)) := by
  simp only [caiFuFourPowerSampleCoordinateRowsProgram,
    Program.comp_run, Program.fanout_run,
    fourSampleCountSuccessor_run,
    caiFuVirtualRightEQFourDegreeProgram_run, unaryRange_run,
    retainedWordRow_run]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro i _
  exact caiFuFourPowerSampleCoordinatesProgram_exact P A input i

variable (caps : ActualEqualityCaps P.palette)
variable (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))

/-- One paid query word per source-dependent sample, retaining the
complete planar source and original-palette signature labels. -/
def caiFuFourPowerSampleQueriesProgram :
    Program (PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
      (List (PlaneInput P))
      (planeInputBitEncoding (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]))
      (listBitEncoding (planeInputBitEncoding P)) := by
  let sourceBits := planeInputBitEncoding (P.extend []
    [caiFuFourTableSignature caiFuRightEQFourTable])
  let count := (fourSampleCountSuccessor).comp
    (caiFuVirtualRightEQFourDegreeProgram P)
  let indices := unaryRange.comp count
  exact (retainedWordRow (caiFuFourPowerSampleQueryProgram P caps source)).comp
    ((Program.identity sourceBits).fanout indices)

/-- The four-power sample queries program writes the sample queries. -/
theorem caiFuFourPowerSampleQueriesProgram_run
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    (caiFuFourPowerSampleQueriesProgram P caps source).run input =
      (List.range (caiFuFourMarkedDegree P input.val + 1)).map
        (fun i => (caiFuFourPowerSampleQueryProgram P caps source).run
          (input, i)) := by
  simp [caiFuFourPowerSampleQueriesProgram,
    fourSampleCountSuccessor_run,
    caiFuVirtualRightEQFourDegreeProgram_run,
    retainedWordRow_run, unaryRange_run]

end

end SymPlGH.Bridge
