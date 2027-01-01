module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimInvariant
public import Mathlib.Tactic

/-!
# Explicit bit-size bound for well-formed elimination states

The physical matrix is row-major with one framed bit row per variable.
For a square table of side `n`, its encoding uses at most a quadratic
number of bits. The two separate extracted block-tag lists use a
linear number of bits per entry. These inequalities are stated for
the exact encodings used by the one-step and capped-fold programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

private theorem phase4_size_le_two (tag : Fin 4) :
    phase4BitEncoding.size tag ≤ 2 := by
  fin_cases tag <;> decide

private theorem pairPhase_size_le_seven
    (tags : Fin 4 × Fin 4) :
    (prodBitEncoding phase4BitEncoding
      phase4BitEncoding).size tags ≤ 7 := by
  have hfirst := phase4_size_le_two tags.1
  have hsecond := phase4_size_le_two tags.2
  simp only [prodBitEncoding_size]
  omega

/-- A square Boolean matrix of side `n` has encoded size at most `8 n² + 6 n + 2`. -/
theorem booleanFullPhaseMatrix_size_le
    (matrix : BooleanMatrix)
    (hsquare : ∀ row ∈ matrix,
      row.length = matrix.length) :
    booleanMatrixEncoding.size matrix ≤
      8 * matrix.length * matrix.length +
        6 * matrix.length + 2 := by
  let n := matrix.length
  have hrow (row : List Bool) (hmem : row ∈ matrix) :
      (listBitEncoding boolBitEncoding).size row ≤
        4 * n + 2 := by
    have h := listBitEncoding_size_le
      boolBitEncoding row 1
      (by intro bit _; simp)
    rw [hsquare row hmem] at h
    dsimp only [n]
    nlinarith
  have hmatrix := listBitEncoding_size_le
    (listBitEncoding boolBitEncoding)
    matrix (4 * n + 2) hrow
  dsimp only [n] at *
  nlinarith

/-- A list of `n` phase tags has encoded size at most `6 n + 2`. -/
theorem booleanFullPhaseTags_size_le
    (tags : List (Fin 4)) :
    (listBitEncoding phase4BitEncoding).size tags ≤
      6 * tags.length + 2 := by
  have h := listBitEncoding_size_le
    phase4BitEncoding tags 2
    (by intro tag _; exact phase4_size_le_two tag)
  nlinarith

/-- A list of `n` pairs of phase tags has encoded size at most `16 n + 2`. -/
theorem booleanFullPhasePairs_size_le
    (pairs : List (Fin 4 × Fin 4)) :
    (listBitEncoding
      (prodBitEncoding phase4BitEncoding
        phase4BitEncoding)).size pairs ≤
      16 * pairs.length + 2 := by
  have h := listBitEncoding_size_le
    (prodBitEncoding phase4BitEncoding
      phase4BitEncoding) pairs 7
    (by intro tags _; exact pairPhase_size_le_seven tags)
  nlinarith

/-- A precise quadratic envelope in the current matrix dimension and
the lengths of the extracted block-tag lists. -/
theorem booleanFullPhaseElimState_size_le
    (state : BooleanFullPhaseElimState)
    (hwell : BooleanFullPhaseTable.WellFormed state.1) :
    booleanFullPhaseElimStateEncoding.size state ≤
      32 * state.1.1.length * state.1.1.length +
        36 * state.1.1.length +
          12 * state.2.1.length +
            16 * state.2.2.length + 22 := by
  let n := state.1.1.length
  have hmatrix := booleanFullPhaseMatrix_size_le
    state.1.1 hwell.2
  have hphases := booleanFullPhaseTags_size_le
    state.1.2
  have hunary := booleanFullPhaseTags_size_le
    state.2.1
  have hpairs := booleanFullPhasePairs_size_le
    state.2.2
  have haligned : state.1.2.length = n := hwell.1
  simp only [booleanFullPhaseElimStateEncoding,
    booleanFullPhaseBranchInputEncoding,
    booleanFullDiagonalStepInputEncoding,
    gaussianBlockInputEncoding,
    prodBitEncoding_size] at ⊢
  dsimp only [n] at *
  nlinarith

end SymPlGH.Complexity.Structured
