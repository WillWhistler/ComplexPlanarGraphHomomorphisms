module

public import SymPlGH.Core.Matrix.MatrixRankOneEntryBound

/-!
# Coordinate displacement under a guarded square-root reciprocal

Weighted matrix Cauchy–Schwarz bounds the normalized image of a cut
normal by the diagonal of the positive-definite shape. A reciprocal
within twice the exact reciprocal gives an entry bound independent
of the normal's coordinate size.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- A guarded reciprocal-square-root displacement is bounded by
twice the input shape's absolute entry bound. -/
theorem matrix_posDef_guarded_image_abs_le
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef)
    (normal : Fin n → ℝ)
    (hnormal : normal ≠ 0)
    (M : ℝ) (hM : 1 ≤ M)
    (hentry : ∀ row column,
      |A row column| ≤ M)
    (reciprocal : ℝ)
    (hguard :
      let root := Real.sqrt
        (normal ⬝ᵥ (A *ᵥ normal))
      0 ≤ reciprocal * root ∧
        reciprocal * root ≤ 2)
    (row : Fin n) :
    |reciprocal * (A *ᵥ normal) row| ≤
      2 * M := by
  let q := normal ⬝ᵥ (A *ᵥ normal)
  let root := Real.sqrt q
  have hq : 0 < q :=
    hA.dotProduct_mulVec_pos hnormal
  have hrootSq : root ^ 2 = q := by
    exact Real.sq_sqrt hq.le
  have himageSq :=
    matrix_posDef_image_entry_sq_le_diagonal
      A hA normal row
  have hdiag : A row row ≤ M :=
    (le_abs_self _).trans (hentry row row)
  have himageBound :
      ((A *ᵥ normal) row) ^ 2 ≤ M * q :=
    himageSq.trans
      (mul_le_mul_of_nonneg_right hdiag hq.le)
  have hscale :
      0 ≤ reciprocal * root ∧
        reciprocal * root ≤ 2 := hguard
  have hscaleSq :
      (reciprocal * root) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (reciprocal * root)]
  have hrq : reciprocal ^ 2 * q ≤ 4 := by
    nlinarith [hscaleSq]
  have hproduct :
      (reciprocal * (A *ᵥ normal) row) ^ 2 ≤
        (2 * M) ^ 2 := by
    calc
      (reciprocal * (A *ᵥ normal) row) ^ 2 =
          reciprocal ^ 2 *
            ((A *ᵥ normal) row) ^ 2 := by ring
      _ ≤ reciprocal ^ 2 * (M * q) :=
        mul_le_mul_of_nonneg_left
          himageBound (sq_nonneg _)
      _ = M * (reciprocal ^ 2 * q) := by ring
      _ ≤ M * 4 :=
        mul_le_mul_of_nonneg_left
          hrq (by linarith)
      _ ≤ (2 * M) ^ 2 := by
        nlinarith [mul_nonneg
          (sub_nonneg.mpr hM)
          (show 0 ≤ M by linarith)]
  nlinarith [sq_abs
    (reciprocal * (A *ᵥ normal) row),
    abs_nonneg
      (reciprocal * (A *ᵥ normal) row)]

end SymPlGH.Core
