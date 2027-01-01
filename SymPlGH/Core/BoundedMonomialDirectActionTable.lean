module

public import SymPlGH.Core.BoundedMonomialDirectMatrixFactors

/-!
# Direct field-level bounded monomial action tables

The matrix entries in this file use the executable bounded coefficient
fold, supplied with a complete coordinate list. The exactness theorem
discharges the algebraic `SuppliedBoundedMatrixActionTable.correct`
resource. A polynomial-time TM2 producer over an encoded number field
needs separate costed multinomial, power, and field-arithmetic loops.
-/

@[expose] public section

namespace SymPlGH

variable {X F A : Type} [Fintype X] [DecidableEq X] [Field F]

/-- The computable finite-table entry for one matrix generator. -/
def directBoundedMatrixActionEntry
    (coordinates : List (X × X))
    (n : ℕ) (G : Matrix X X F)
    (source target : BoundedMonomialExponent (X × X) n) : F :=
  executableLinearPowerProductCoefficient n
    (matrixActionFactorList coordinates n G source)
    (finiteExponentFinsupp n target.1)

omit [DecidableEq X] in
/-- The computable finite exponent table agrees with the
semantic `Finsupp` representation of a bounded feature. -/
theorem finiteExponentFinsupp_eq_bounded
    (n : ℕ) (target : BoundedMonomialExponent (X × X) n) :
    finiteExponentFinsupp n target.1 =
      boundedExponentFinsupp (X × X) n target := by
  apply Finsupp.ext
  intro ij
  simp

/-- Every direct action entry is the symbolic substitution
coefficient, provided the coordinate list covers the input matrix. -/
theorem directBoundedMatrixActionEntry_eq_coefficient
    (coordinates : List (X × X))
    (hdistinct : coordinates.Nodup)
    (hcover : coordinates.toFinset = Finset.univ)
    (n : ℕ) (G : Matrix X X F)
    (source target : BoundedMonomialExponent (X × X) n) :
    directBoundedMatrixActionEntry coordinates n G source target =
      boundedMonomialSubstitutionCoefficients
        (X × X) F n (matrixLeftEntryPolynomial G)
        (matrixLeftEntryPolynomial_totalDegree_le_one G)
        source target := by
  unfold directBoundedMatrixActionEntry
  rw [finiteExponentFinsupp_eq_bounded]
  rw [executableLinearPowerProductCoefficient_bounded_eq_coeff]
  rw [matrixActionFactorList_product_eq_substituted
    coordinates hdistinct hcover]
  rfl

/-- Field-level table data computed by the direct coefficient fold. -/
def directBoundedMatrixActionTable
    (coordinates : List (X × X))
    (n : ℕ) (G : Matrix X X F) :
    Matrix (BoundedMonomialExponent (X × X) n)
      (BoundedMonomialExponent (X × X) n) F :=
  fun source target =>
    directBoundedMatrixActionEntry coordinates n G source target

/-- The direct table acts correctly on every matrix feature vector. -/
theorem directBoundedMatrixActionTable_correct
    (coordinates : List (X × X))
    (hdistinct : coordinates.Nodup)
    (hcover : coordinates.toFinset = Finset.univ)
    (n : ℕ) (G M : Matrix X X F) :
    Matrix.mulVec (directBoundedMatrixActionTable coordinates n G)
        (directBoundedMonomialFeatureVector (F := F) n
          (matrixCoordinates M)) =
      directBoundedMonomialFeatureVector (F := F) n
        (matrixCoordinates (G * M)) := by
  have haction := boundedMonomialMatrixLeftAction_apply_feature n G M
  funext source
  have hsource := congrArg (fun v => v source) haction
  simp only [boundedMonomialMatrixLeftAction,
    boundedMonomialSubstitutionAction,
    directBoundedMonomialFeatureVector_eq,
    Matrix.mulVec_apply_eq_sum,
    directBoundedMatrixActionTable,
    directBoundedMatrixActionEntry_eq_coefficient
      coordinates hdistinct hcover] at *
  exact hsource

end SymPlGH
