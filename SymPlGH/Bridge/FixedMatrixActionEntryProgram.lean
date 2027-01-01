module

public import SymPlGH.Bridge.FixedMatrixRowPowerFoldProgram
public import SymPlGH.Core.BoundedMonomialDirectActionTable

/-!
# Fixed-palette bounded matrix action entry machine

The finite list of matrix coordinates and the generator matrix are
compiled constants. The source supplies one unary degree for each
coordinate, plus a unary common bound and a binary target exponent
row. The fixed-depth row-power fold then computes exactly the direct
bounded action-table entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Regard left multiplication by a fixed matrix as a linear map on
matrix-coordinate variables. -/
def matrixCoordinateLinearMatrix
    {F : Type} [Field F] (G : Matrix X X F) :
    Matrix (X × X) (X × X) F :=
  fun ij kl => matrixLeftLinearCoefficient G ij kl

omit [Fintype X] in
/-- The coordinate linear matrix has the left linear coefficients as entries. -/
@[simp] theorem matrixCoordinateLinearMatrix_apply
    {F : Type} [Field F] (G : Matrix X X F)
    (ij kl : X × X) :
    matrixCoordinateLinearMatrix G ij kl =
      matrixLeftLinearCoefficient G ij kl := rfl

/-- The powers supplied in the same order as the fixed coordinate
list. They are unary in the physical machine input. -/
def matrixActionDegreeList
    (coordinates : List (X × X)) (n : ℕ)
    (source : BoundedMonomialExponent (X × X) n) :
    List ℕ :=
  coordinates.map fun ij => (source.1 ij).val

omit [DecidableEq X] in
/-- The degree list of the matrix action has one entry per coordinate pair. -/
@[simp] theorem matrixActionDegreeList_length
    (coordinates : List (X × X)) (n : ℕ)
    (source : BoundedMonomialExponent (X × X) n) :
    (matrixActionDegreeList coordinates n source).length =
      coordinates.length := by
  simp [matrixActionDegreeList]

/-- The fixed-fold symbolic factors are exactly the direct
matrix action factors, including their supplied coordinate order. -/
theorem fixedMatrixRowPowerFactors_matrixActionDegreeList
    {F : Type} [Field F]
    (coordinates : List (X × X)) (n : ℕ)
    (G : Matrix X X F)
    (source : BoundedMonomialExponent (X × X) n) :
    fixedMatrixRowPowerFactors
        (matrixCoordinateLinearMatrix G)
        coordinates (matrixActionDegreeList coordinates n source) =
      matrixActionFactorList coordinates n G source := by
  induction coordinates with
  | nil => rfl
  | cons ij rest ih =>
      simp [fixedMatrixRowPowerFactors,
        matrixActionDegreeList, matrixActionFactorList,
        matrixCoordinateLinearMatrix]
      simpa [matrixActionDegreeList,
        matrixActionFactorList] using ih

/-- One standard-TM2 machine for a fixed generator and a fixed
coordinate list. The source-side powers and common bound are unary. -/
noncomputable def fixedMatrixActionEntryProgram
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) :
    Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding :=
  fixedMatrixRowPowerFoldProgram P
    (matrixCoordinateLinearMatrix G) coordinates

/-- Exact value on source-degree data aligned with the fixed
coordinate list and on a canonical bounded target exponent. -/
theorem fixedMatrixActionEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X))
    (n : ℕ)
    (source target : BoundedMonomialExponent (X × X) n) :
    (fixedMatrixActionEntryProgram P G coordinates).run
      ((matrixActionDegreeList coordinates n source, n),
        boundedExponentBinaryCoordinates n target) =
      directBoundedMatrixActionEntry coordinates n G
        source target := by
  rw [fixedMatrixActionEntryProgram,
    fixedMatrixRowPowerFoldProgram_run_eq_coeff,
    fixedMatrixRowPowerFactors_matrixActionDegreeList]
  unfold directBoundedMatrixActionEntry
  rw [finiteExponentFinsupp_eq_bounded]
  exact (executableLinearPowerProductCoefficient_bounded_eq_coeff
    n (matrixActionFactorList coordinates n G source)
    target).symm

end SymPlGH.Bridge
