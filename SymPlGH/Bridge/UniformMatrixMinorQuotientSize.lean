module

public import SymPlGH.Bridge.ExactMatrixOutputSize
public import SymPlGH.Complexity.SizeRelationProduct
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Problem.PresentationMatrixEncodingBridge

/-!
# One uniform fixed-field bound for all selected minor quotients

The earlier selected-minor theorem is polymorphic in matrix dimension,
but its packaged `PolynomialOutputSize` witness sits inside each fixed
dimension. Here the explicit determinant and subtable polynomials are
composed before choosing the dimension. The result supplies a single
polynomial, depending only on the fixed presentation, for arbitrary
matrix sizes and adaptive row/column selections. This is the scalar
size theorem needed by an original-minor Pfaffian invariant.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity

/-- Uniform determinant-minor size polynomial, independent of matrix
dimension and selected index maps. -/
noncomputable def uniformMinorDeterminantPolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  Polynomial.C 12 *
    (presentationDeterminantOutputPolynomial P).comp
      matrixSubtableSizePolynomial

/-- A minor of a matrix has size bounded by a uniform polynomial in the matrix size. -/
theorem selectedDeterminant_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    (n k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) P.K)
    (rows columns : Fin k → Fin n) :
    P.bitEncoding.size
      (show Matrix (Fin k) (Fin k) P.K from
        fun i j => M (rows i) (columns j)).det ≤
      (uniformMinorDeterminantPolynomial P).eval
        ((presentationDeterminantMatrixEncoding P n).size M) := by
  let minor : Matrix (Fin k) (Fin k) P.K :=
    fun i j => M (rows i) (columns j)
  let W := (presentationDeterminantMatrixEncoding P n).size M
  have hfield :=
    fieldBitEncoding_size_le_twelve_encodeValue_length
      P minor.det
  have hdet :=
    encodeValue_determinant_length_le_polynomial_eval
      P minor
  have hsub := presentationMatrix_subtable_size_le_polynomial
    P n k hk M rows columns
  have hmono := (polynomial_eval_mono
    (presentationDeterminantOutputPolynomial P)) hsub
  calc
    P.bitEncoding.size minor.det ≤
        12 * (encodeValue P minor.det).length := hfield
    _ ≤ 12 *
        (presentationDeterminantOutputPolynomial P).eval
          ((presentationDeterminantMatrixEncoding P k).size
            minor) := Nat.mul_le_mul_left 12 hdet
    _ ≤ 12 *
        (presentationDeterminantOutputPolynomial P).eval
          (matrixSubtableSizePolynomial.eval W) :=
      Nat.mul_le_mul_left 12 hmono
    _ = (uniformMinorDeterminantPolynomial P).eval W := by
      simp [uniformMinorDeterminantPolynomial]

/-- The fixed-presentation field division program has one polynomial
output bound independent of every matrix dimension. -/
noncomputable def uniformMinorQuotientPolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  let divisionPolynomial :=
    Classical.choose
      P.divisionProgram.outputSize.exists_polynomial_majorant
  divisionPolynomial.comp
    (3 * uniformMinorDeterminantPolynomial P + 1)

/-- A quotient of selected matrix minors is bounded by a uniform polynomial. -/
theorem selectedMinorQuotient_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    (n firstSize secondSize : ℕ)
    (hfirst : firstSize ≤ n)
    (hsecond : secondSize ≤ n)
    (M : Matrix (Fin n) (Fin n) P.K)
    (firstRows firstColumns : Fin firstSize → Fin n)
    (secondRows secondColumns : Fin secondSize → Fin n) :
    P.bitEncoding.size
      ((show Matrix (Fin firstSize) (Fin firstSize) P.K from
          fun i j => M (firstRows i) (firstColumns j)).det /
        (show Matrix (Fin secondSize) (Fin secondSize) P.K from
          fun i j => M (secondRows i) (secondColumns j)).det) ≤
      (uniformMinorQuotientPolynomial P).eval
        ((presentationDeterminantMatrixEncoding P n).size M) := by
  let numerator :=
    (show Matrix (Fin firstSize) (Fin firstSize) P.K from
      fun i j => M (firstRows i) (firstColumns j)).det
  let denominator :=
    (show Matrix (Fin secondSize) (Fin secondSize) P.K from
      fun i j => M (secondRows i) (secondColumns j)).det
  let W := (presentationDeterminantMatrixEncoding P n).size M
  let Q := uniformMinorDeterminantPolynomial P
  let R := Classical.choose
    P.divisionProgram.outputSize.exists_polynomial_majorant
  have hnum : P.bitEncoding.size numerator ≤ Q.eval W :=
    selectedDeterminant_size_le_uniformPolynomial
      P n firstSize hfirst M firstRows firstColumns
  have hden : P.bitEncoding.size denominator ≤ Q.eval W :=
    selectedDeterminant_size_le_uniformPolynomial
      P n secondSize hsecond M secondRows secondColumns
  have hpair :
      (prodBitEncoding P.bitEncoding P.bitEncoding).size
          (numerator, denominator) ≤
        (3 * Q + 1).eval W := by
    simp only [prodBitEncoding_size]
    simp only [Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    omega
  have hdivision :=
    (Classical.choose_spec
      P.divisionProgram.outputSize.exists_polynomial_majorant)
      (numerator, denominator)
  have hmono := (polynomial_eval_mono R) hpair
  calc
    P.bitEncoding.size (numerator / denominator) ≤
        R.eval
          ((prodBitEncoding P.bitEncoding P.bitEncoding).size
            (numerator, denominator)) := by
      simpa [R, P.divisionProgram_run] using hdivision
    _ ≤ R.eval ((3 * Q + 1).eval W) := hmono
    _ = (uniformMinorQuotientPolynomial P).eval W := by
      simp [uniformMinorQuotientPolynomial, R, Q]

end SymPlGH.Bridge
