module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseDiagonalPivot
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivot

/-!
# Symmetry of local full-polar matrix updates

Both complete pivot packets compute a new full-polar matrix from a
symmetrical source. Their local cell formulas preserve symmetry
before any row or column deletion. The two-index formula includes
the odd-pivot terms, so this fact does not silently replace the full
polar form with an ordinary alternating form.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The Boolean matrix is symmetric at every pair of indices. -/
def BooleanMatrixSymmetricTotal (matrix : BooleanMatrix) : Prop :=
  ∀ i j, booleanMatrixGet matrix (i, j) =
    booleanMatrixGet matrix (j, i)

/-- The diagonal-pivot cell update of a symmetric polar matrix is symmetric in its two indices. -/
theorem booleanFullDiagonalCell_symmetric
    (context : BooleanFullDiagonalContext)
    (hsymmetric : BooleanMatrixSymmetricTotal
      context.1.2)
    (i j : ℕ) :
    booleanFullDiagonalCell context (i, j) =
      booleanFullDiagonalCell context (j, i) := by
  have hij := hsymmetric i j
  have hip := hsymmetric i context.1.1
  have hjp := hsymmetric j context.1.1
  simp only [booleanFullDiagonalCell]
  rw [hij, hip, hjp]
  simp [Bool.and_comm]

/-- The pair-pivot cell formula is symmetric under exchanging the two cells. -/
theorem pivotFullPair_symmetric
    (bij aiq ajp aip ajq oddp oddq : Bool) :
    SymPlGH.Core.pivotFullPair
      bij aiq ajp aip ajq oddp oddq =
    SymPlGH.Core.pivotFullPair
      bij ajq aip ajp aiq oddp oddq := by
  cases bij <;> cases aiq <;> cases ajp <;>
    cases aip <;> cases ajq <;> cases oddp <;>
      cases oddq <;> decide

/-- The pair-pivot cell update of a symmetric polar matrix is symmetric in its two indices. -/
theorem booleanFullPivotPair_symmetric
    (context : BooleanFullPhasePivotContext)
    (hsymmetric : BooleanMatrixSymmetricTotal
      context.1.2)
    (i j : ℕ) :
    booleanFullPivotPair context (i, j) =
      booleanFullPivotPair context (j, i) := by
  let p := context.1.1.1
  let q := context.1.1.2
  have hij := hsymmetric i j
  have hiq := hsymmetric i q
  have hjp := hsymmetric j p
  have hip := hsymmetric i p
  have hjq := hsymmetric j q
  simp only [booleanFullPivotPair]
  rw [hij, hiq, hjp, hip, hjq]
  exact pivotFullPair_symmetric _ _ _ _ _ _ _

end SymPlGH.Complexity.Structured
