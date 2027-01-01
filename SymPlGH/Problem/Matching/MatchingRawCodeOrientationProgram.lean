module

public import SymPlGH.Problem.Matching.MatchingRawCodePfaffianCertificate
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolverMachine

/-!
# Certified polynomial-time odd-face orientation from matching RawCode

The RawCode producer builds a dense numeric face-incidence system. The
generic standard TM2 solver then prints one Boolean flip per right edge
row, or `none` if the face equations are inconsistent. On a well-formed
matching code both outcomes have the exact semantic certificates needed
by the planar signed Pfaffian identity.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev B_matchingRawCodeOrientationProgram := boolBitEncoding
abbrev LB_matchingRawCodeOrientationProgram := listBitEncoding B_matchingRawCodeOrientationProgram
abbrev OV_matchingRawCodeOrientationProgram := optionBitEncoding LB_matchingRawCodeOrientationProgram

/-- A standard two-tape polynomial-time program for exact odd-face
orientation on an arbitrary matching RawCode. It is total on malformed
codes; the correctness claims below use well-formedness. -/
noncomputable def rawCodeMatchingOddFaceOrientationProgram :
    Program RawCode (Option (List Bool))
      rawCodeBitEncoding OV_matchingRawCodeOrientationProgram :=
  solveNumericIncidenceParityProgram.comp
    rawCodeMatchingNumericIncidenceInputProgram

/-- The odd-face orientation program solves the incidence parity system built from the dense
    targets and face endpoint pairs of the code. -/
@[simp] theorem rawCodeMatchingOddFaceOrientationProgram_run
    (code : RawCode) :
    rawCodeMatchingOddFaceOrientationProgram.run code =
      solveNumericIncidenceParity
        (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
        (rawCodeMatchingFaceEndpointPairsProgram.run code) := by
  simp [rawCodeMatchingOddFaceOrientationProgram]

/-- The successful standard TM2 orientation program yields the exact
signed Pfaffian certificate for a planar matching code. -/
theorem finiteEliminationValue_eq_holant_of_encodedOddFaces
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hplanar : code.IsPlane)
    (toggles : List Bool)
    (hresult : rawCodeMatchingOddFaceOrientationProgram.run code =
      some toggles)
    (base : Finset (Fin code.right.length))
    (hbase : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode
        hvertices) base)
    (hbaseWeight :
      (∏ row ∈ base,
        (allMatchingGraphEdges degrees weights code hcode
          hvertices row).weight) ≠ 0) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode
          hvertices)
        (fun row => zmod2FlipBool
          (matchingFlipOfBits code toggles row)))) =
      ((orientationCharacter
          (fun row => zmod2FlipBool
            (matchingFlipOfBits code toggles row)) base *
        matchingSetSign
          (allMatchingGraphEdges degrees weights code hcode
            hvertices)
          base hbase : ℤ) : K) *
        holant (palette degrees weights) code := by
  exact finiteEliminationValue_eq_holant_of_boolOddFaces
    degrees weights code hcode hvertices hplanar
      toggles
      (by simpa only [rawCodeMatchingOddFaceOrientationProgram_run]
        using hresult)
      base hbase hbaseWeight

/-- A `none` result from the standard TM2 orientation program certifies
both exact zero outputs, without needing a plane assumption. -/
theorem finiteEliminationValue_eq_zero_of_encodedOddFaces_none
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hresult : rawCodeMatchingOddFaceOrientationProgram.run code =
      none)
    (flip : Fin code.right.length → Bool) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode
          hvertices) flip)) = 0 ∧
      holant (palette degrees weights) code = 0 := by
  exact finiteEliminationValue_eq_zero_of_boolOddFaces_none
    degrees weights code hcode hvertices
    (by simpa only [rawCodeMatchingOddFaceOrientationProgram_run]
      using hresult)
    flip

end SymPlGH.Problem.Matching
