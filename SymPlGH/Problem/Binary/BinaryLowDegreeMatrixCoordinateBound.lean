module

public import SymPlGH.Problem.Binary.BinaryLowDegreeMatrixStep
public import SymPlGH.Statement.CoordinateVariableProduct
public import Mathlib.Tactic

/-!
# Shared coordinate bounds for two-colour transfer products

The four entries of a transfer matrix use one common rational-coordinate
denominator. Matrix multiplication preserves this invariant: each output
entry sums two products with the same denominator. This is the arithmetic
invariant needed for a polynomial-size variable-length matrix fold.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement
open scoped Classical

/-- All rational coordinates occurring in the four entries of a
two-colour matrix. -/
def binaryMatrixCoordinateValues {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) : Finset ℚ :=
  Finset.univ.image (fun ij : Fin 2 × Fin 2 × Fin P.dimension =>
    P.coordinates (M ij.1 ij.2.1) ij.2.2)

/-- Every coordinate of every matrix entry lies in the coordinate value set of the matrix. -/
theorem binaryMatrixCoordinate_mem {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K)
    (i j : Fin 2) (k : Fin P.dimension) :
    P.coordinates (M i j) k ∈ binaryMatrixCoordinateValues P M := by
  unfold binaryMatrixCoordinateValues
  exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, rfl⟩

/-- The common denominator and numerator bound of a matrix simultaneously
control each of its four field entries. -/
theorem binaryMatrix_coordinateBound_self {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) (i j : Fin 2) :
    P.CoordinateBound
      (commonDenominator (binaryMatrixCoordinateValues P M))
      (commonNumeratorBound (binaryMatrixCoordinateValues P M))
      (M i j) := by
  refine ⟨commonDenominator_pos _, ?_⟩
  intro k
  let q := P.coordinates (M i j) k
  exact ⟨commonNumerator (binaryMatrixCoordinateValues P M) q,
    (commonNumerator_eq _
      (binaryMatrixCoordinate_mem P M i j k)).symm,
    commonNumerator_natAbs_le _
      (binaryMatrixCoordinate_mem P M i j k)⟩

/-- One transfer multiplication preserves a common bound across all four
entries. The factor two is exactly the two intermediate colours. -/
theorem binaryMatrix_coordinateBound_mul {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (DA BA DB BB : ℕ)
    (hA : ∀ i j, P.CoordinateBound DA BA (A i j))
    (hB : ∀ i j, P.CoordinateBound DB BB (B i j))
    (i j : Fin 2) :
    P.CoordinateBound
      (DA * DB * commonDenominator P.structureValues)
      (2 * (P.dimension * P.dimension * BA * BB *
        commonNumeratorBound P.structureValues))
      ((A * B) i j) := by
  let D := DA * DB * commonDenominator P.structureValues
  let N := P.dimension * P.dimension * BA * BB *
    commonNumeratorBound P.structureValues
  have hterm (k : Fin 2) :
      P.CoordinateBound D N (A i k * B k j) := by
    simpa only [D, N] using
      ((hA i k).mul P (hB k j))
  rw [Matrix.mul_apply]
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Fin 2))
    (fun k => A i k * B k j) D N
    (Nat.mul_pos (Nat.mul_pos (hA i 0).denominator_pos
      (hB 0 j).denominator_pos)
      (commonDenominator_pos P.structureValues))
    (by intro k _; exact hterm k)
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum

/-- One input matrix contributes its shared entry denominator and the
fixed structure-constant denominator to a matrix-product accumulator. -/
def binaryMatrixDenFactor {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) : ℕ :=
  commonDenominator (binaryMatrixCoordinateValues P M) *
    commonDenominator P.structureValues

/-- One input matrix contributes its shared numerator bound, the fixed
structure constants, and the two-colour summation factor. -/
def binaryMatrixNumFactor {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) : ℕ :=
  2 * P.dimension * P.dimension *
    commonNumeratorBound (binaryMatrixCoordinateValues P M) *
    commonNumeratorBound P.structureValues

/-- Every prefix of a variable matrix product has a common coordinate
denominator. The numerator and denominator are products of one factor
per physically supplied input matrix, so their binary lengths add. -/
theorem binaryMatrixFold_coordinateBound {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (initial : Matrix (Fin 2) (Fin 2) P.K)
    (entries : List (Matrix (Fin 2) (Fin 2) P.K))
    (D0 B0 : ℕ)
    (hinitial : ∀ i j, P.CoordinateBound D0 B0 (initial i j))
    (i j : Fin 2) :
    P.CoordinateBound
      (D0 * (entries.map (binaryMatrixDenFactor P)).prod)
      (B0 * (entries.map (binaryMatrixNumFactor P)).prod)
      (entries.foldl (fun state entry => state * entry) initial i j) := by
  induction entries generalizing initial D0 B0 with
  | nil => simpa using hinitial i j
  | cons head tail ih =>
      have hstep (a b : Fin 2) :
          P.CoordinateBound
            (D0 * binaryMatrixDenFactor P head)
            (B0 * binaryMatrixNumFactor P head)
            ((initial * head) a b) := by
        have h := binaryMatrix_coordinateBound_mul P initial head
          D0 B0
          (commonDenominator (binaryMatrixCoordinateValues P head))
          (commonNumeratorBound (binaryMatrixCoordinateValues P head))
          hinitial
          (binaryMatrix_coordinateBound_self P head) a b
        simpa [binaryMatrixDenFactor, binaryMatrixNumFactor,
          Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      have htail := ih (initial * head)
        (D0 * binaryMatrixDenFactor P head)
        (B0 * binaryMatrixNumFactor P head) hstep
      simpa only [List.foldl_cons, List.map_cons, List.prod_cons,
        Nat.mul_assoc] using htail

end SymPlGH.GHStatement
