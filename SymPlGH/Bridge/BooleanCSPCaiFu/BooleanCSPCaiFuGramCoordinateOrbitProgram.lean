module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramSourceHomogeneous
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeCoordinateOrbitProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Paid Cayley–Hamilton coordinates of physical Gram powers

The two-coordinate recurrence is a fixed three-coordinate linear orbit
with a dummy zero coordinate. Thus the unary-marker orbit
machine supplies its exact polynomial-time and output-size bounds.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable (P : Presentation 2)

def gramCoordinateTransition (G : Matrix (Fin 2) (Fin 2) P.K) :
    Matrix (Fin 3) (Fin 3) P.K :=
  !![0, -G.det, 0; 1, G.trace, 0; 0, 0, 0]

def gramCoordinateInitial : Fin 3 → P.K := ![0,1,0]

private theorem gramCoordinateTransition_mulVec
    (G : Matrix (Fin 2) (Fin 2) P.K) (a b : P.K) :
    gramCoordinateTransition P G *ᵥ ![a,b,0] =
      ![-G.det * b, a + G.trace * b, 0] := by
  ext i
  fin_cases i <;>
    simp [gramCoordinateTransition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private theorem gramCoordinateTransition_power
    (G : Matrix (Fin 2) (Fin 2) P.K) (n : ℕ) :
    (gramCoordinateTransition P G) ^ n *ᵥ gramCoordinateInitial P =
      ![(binaryMatrixPowerPair G.trace G.det (n + 1)).1,
        (binaryMatrixPowerPair G.trace G.det (n + 1)).2, 0] := by
  induction n with
  | zero =>
    simp [gramCoordinateInitial, binaryMatrixPowerPair]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    rw [gramCoordinateTransition_mulVec]
    simp only [binaryMatrixPowerPair_succ]

/-- Source-paid exact Gram-power coordinate pair. One unary frame
per physical transfer step is supplied by the caller. -/
def caiFuGramCoordinateOrbitProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program (List Unit) (P.K × P.K)
      (listBitEncoding unitBitEncoding)
      (prodBitEncoding P.bitEncoding P.bitEncoding) := by
  let orbit := threeCoordinateOrbitProgram P
    (gramCoordinateTransition P G) (gramCoordinateInitial P)
  let first := projectFirst P.bitEncoding
    (prodBitEncoding P.bitEncoding P.bitEncoding)
  let second := (projectFirst P.bitEncoding P.bitEncoding).comp
    (projectSecond P.bitEncoding (prodBitEncoding P.bitEncoding P.bitEncoding))
  exact (first.fanout second).comp orbit

/-- The Gram coordinate orbit program computes the coordinates of the Gram powers. -/
theorem caiFuGramCoordinateOrbitProgram_exact
    (G : Matrix (Fin 2) (Fin 2) P.K) (markers : List Unit) :
    (caiFuGramCoordinateOrbitProgram P G).run markers =
      binaryMatrixPowerPair G.trace G.det (markers.length + 1) := by
  simp only [caiFuGramCoordinateOrbitProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    threeCoordinateOrbitProgram_exact]
  rw [gramCoordinateTransition_power]
  rfl

/-- The coefficient pair printer uses exactly the same paid source
count and bounded unary markers as the physical sample query. -/
def caiFuGramSampleCoordinatesProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × ℕ)
      (P.K × P.K)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        natBitEncoding)
      (prodBitEncoding P.bitEncoding P.bitEncoding) := by
  let sourceBits := planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature])
  let source := projectFirst sourceBits natBitEncoding
  let index := projectSecond sourceBits natBitEncoding
  let degree := (caiFuVirtualRightEqualityDegreeProgram P).comp source
  let markers := caiFuRightDiagonalMarkerProgram.comp (degree.fanout index)
  exact (caiFuGramCoordinateOrbitProgram P G).comp markers

/-- The Gram sample program returns the identity and Gram coefficients of sample `i`. -/
theorem caiFuGramSampleCoordinatesProgram_exact
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (i : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1)) :
    (caiFuGramSampleCoordinatesProgram P G).run (input, i.val) =
      (binaryGramSampleIdentityCoefficient G i,
        binaryGramSampleGramCoefficient G i) := by
  simp only [caiFuGramSampleCoordinatesProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    caiFuVirtualRightEqualityDegreeProgram_run,
    caiFuRightDiagonalMarkerProgram_run (Nat.le_of_lt_succ i.isLt),
    caiFuGramCoordinateOrbitProgram_exact, List.length_replicate,
    binaryGramSampleIdentityCoefficient, binaryGramSampleGramCoefficient]

/-- The same original-field coordinates in the public exact-answer
encoding used by the homogeneous Lagrange readout. -/
def caiFuGramSampleCoordinatesValueProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × ℕ)
      (P.K × P.K)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        natBitEncoding)
      (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P)) :=
  (((presentation_value_encoding_adapters P).toStatementProgram).parallel
    ((presentation_value_encoding_adapters P).toStatementProgram)).comp
    (caiFuGramSampleCoordinatesProgram P G)

/-- The Gram sample value program returns the identity and Gram coefficients of sample `i`. -/
theorem caiFuGramSampleCoordinatesValueProgram_exact
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (i : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1)) :
    (caiFuGramSampleCoordinatesValueProgram P G).run (input, i.val) =
      (binaryGramSampleIdentityCoefficient G i,
        binaryGramSampleGramCoefficient G i) := by
  change (caiFuGramSampleCoordinatesProgram P G).run (input, i.val) = _
  exact caiFuGramSampleCoordinatesProgram_exact P G input i

def gramSampleCountSuccessor : Program ℕ ℕ
    unaryNatBitEncoding unaryNatBitEncoding :=
  (framedListLengthUnary unitBitEncoding).comp
    ((appendFramedList unitBitEncoding).comp
      (unaryMarkers.fanout
        (constant unaryNatBitEncoding (listBitEncoding unitBitEncoding) [()])))

@[simp] theorem gramSampleCountSuccessor_run (n : ℕ) :
    gramSampleCountSuccessor.run n = n + 1 := by
  simp [gramSampleCountSuccessor, unaryMarkers]

/-- Print all original-field sample pairs in the exact order of the
physical Gram query list, from the source's paid right-row count. -/
def caiFuGramSampleCoordinateRowsProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program (PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
      (List (P.K × P.K))
      (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
      (listBitEncoding (prodBitEncoding (valueBitEncoding P) (valueBitEncoding P))) := by
  let sourceBits := planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature])
  let count := gramSampleCountSuccessor.comp
    (caiFuVirtualRightEqualityDegreeProgram P)
  let indices := unaryRange.comp count
  exact (retainedWordRow (caiFuGramSampleCoordinatesValueProgram P G)).comp
    ((Program.identity sourceBits).fanout indices)

/-- The Gram sample program computes the coordinate rows of the samples. -/
theorem caiFuGramSampleCoordinateRowsProgram_exact
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (caiFuGramSampleCoordinateRowsProgram P G).run input =
      List.ofFn (fun i : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
        (binaryGramSampleIdentityCoefficient G i,
          binaryGramSampleGramCoefficient G i)) := by
  simp only [caiFuGramSampleCoordinateRowsProgram, Program.comp_run,
    Program.fanout_run, gramSampleCountSuccessor_run,
    caiFuVirtualRightEqualityDegreeProgram_run, unaryRange_run,
    retainedWordRow_run]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro i _
  exact caiFuGramSampleCoordinatesValueProgram_exact P G input i

end

end SymPlGH.Bridge
