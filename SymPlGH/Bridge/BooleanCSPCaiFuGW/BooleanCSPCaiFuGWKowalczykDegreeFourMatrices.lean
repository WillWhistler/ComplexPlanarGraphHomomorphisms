module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWEqualNormShiftedEigenPair

/-!
# Kowalczyk Figure 5.3, degree-four transition matrices

The four consecutive matrices are the literal `i+j=4` specializations
`M₁,₃`, `M₂,₂`, `M₃,₁`, `M₄,₀`. This file checks their two scalar shifts,
middle trace, and all four determinants over a commutative ring. The
physical recursive gadget construction and spectral case split are
separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type*} [CommRing K]

/-- The matrix `[[a, 1], [1, b]]`. -/
def kowalczykDegreeFourBase (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, 1; 1, b]

/-- The invariant `x = ab`. -/
def kowalczykDegreeFourX (a b : K) : K := a * b

/-- The invariant `y = a⁴ + b⁴`. -/
def kowalczykDegreeFourY (a b : K) : K := a ^ 4 + b ^ 4

/-- The transition matrix `M₁₃` of Kowalczyk's Figure 5.3. -/
def kowalczykDegreeFourM13 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  kowalczykDegreeFourBase a b * !![a ^ 3, 1; 1, b ^ 3]

/-- The transition matrix `M₂₂` of Kowalczyk's Figure 5.3. -/
def kowalczykDegreeFourM22 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  kowalczykDegreeFourBase a b *
    Matrix.diagonal ![a ^ 3 + b, b ^ 3 + a]

/-- The transition matrix `M₄₀` of Kowalczyk's Figure 5.3. -/
def kowalczykDegreeFourM40 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  kowalczykDegreeFourBase a b *
    Matrix.diagonal ![a ^ 3 + a * b ^ 2, b ^ 3 + a ^ 2 * b]

/-- The degree-four matrix `M13` has trace `Y + 2`. -/
theorem kowalczykDegreeFour_M13_trace (a b : K) :
    (kowalczykDegreeFourM13 a b).trace =
      kowalczykDegreeFourY a b + 2 := by
  simp [kowalczykDegreeFourM13, kowalczykDegreeFourBase,
    kowalczykDegreeFourY, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

/-- The degree-four matrix `M22` has trace `Y + 2 * X`. -/
theorem kowalczykDegreeFour_M22_trace (a b : K) :
    (kowalczykDegreeFourM22 a b).trace =
      kowalczykDegreeFourY a b + 2 * kowalczykDegreeFourX a b := by
  simp [kowalczykDegreeFourM22, kowalczykDegreeFourBase,
    kowalczykDegreeFourX, kowalczykDegreeFourY,
    Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.diagonal_apply,
    Matrix.vecMul_apply_eq_sum]
  ring

/-- The degree-four matrix `M40` has trace `Y + 2 * X ^ 2`. -/
theorem kowalczykDegreeFour_M40_trace (a b : K) :
    (kowalczykDegreeFourM40 a b).trace =
      kowalczykDegreeFourY a b +
        2 * kowalczykDegreeFourX a b ^ 2 := by
  simp [kowalczykDegreeFourM40, kowalczykDegreeFourBase,
    kowalczykDegreeFourX, kowalczykDegreeFourY,
    Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.diagonal_apply,
    Matrix.vecMul_apply_eq_sum]
  ring

/-- The degree-four matrix `M13` has determinant `(X - 1) * (X ^ 3 - 1)`. -/
theorem kowalczykDegreeFour_M13_det (a b : K) :
    (kowalczykDegreeFourM13 a b).det =
      (kowalczykDegreeFourX a b - 1) *
        (kowalczykDegreeFourX a b ^ 3 - 1) := by
  simp [kowalczykDegreeFourM13, kowalczykDegreeFourBase,
    kowalczykDegreeFourX, Matrix.det_mul, Matrix.det_fin_two]
  ring

/-- In Kowalczyk's coordinates `X`, `Y` of the parameters `a`, `b`, the degree-four transition
    matrix `M₂,₂` has determinant `(X - 1)(X³ + X + Y)`. -/
theorem kowalczykDegreeFour_M22_det (a b : K) :
    (kowalczykDegreeFourM22 a b).det =
      (kowalczykDegreeFourX a b - 1) *
        (kowalczykDegreeFourX a b ^ 3 +
          kowalczykDegreeFourX a b +
          kowalczykDegreeFourY a b) := by
  simp [kowalczykDegreeFourM22, kowalczykDegreeFourBase,
    kowalczykDegreeFourX, kowalczykDegreeFourY,
    Matrix.det_mul, Matrix.det_fin_two, Matrix.det_diagonal,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

/-- In Kowalczyk's coordinates `X`, `Y` of the parameters `a`, `b`, the degree-four transition
    matrix `M₄,₀` has determinant `X (X - 1)(2X² + Y)`. -/
theorem kowalczykDegreeFour_M40_det (a b : K) :
    (kowalczykDegreeFourM40 a b).det =
      kowalczykDegreeFourX a b *
        (kowalczykDegreeFourX a b - 1) *
        (2 * kowalczykDegreeFourX a b ^ 2 +
          kowalczykDegreeFourY a b) := by
  simp [kowalczykDegreeFourM40, kowalczykDegreeFourBase,
    kowalczykDegreeFourX, kowalczykDegreeFourY,
    Matrix.det_mul, Matrix.det_fin_two, Matrix.det_diagonal,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

end SymPlGH.Bridge
