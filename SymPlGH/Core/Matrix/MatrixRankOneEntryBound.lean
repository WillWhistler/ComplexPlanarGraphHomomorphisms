module

public import SymPlGH.Core.Matrix.MatrixRankOneMargin

/-!
# Entry bounds for positive-definite rank-one updates

Positive definiteness controls the rank-one correction entrywise
through the diagonal of the input matrix. The bound does not depend
on the cut normal's coordinate size.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- A coordinate of `A c` satisfies the matrix Cauchy–Schwarz
inequality against the corresponding diagonal entry. -/
theorem matrix_posDef_image_entry_sq_le_diagonal
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (normal : Fin n → ℝ)
    (row : Fin n) :
    ((A *ᵥ normal) row) ^ 2 ≤
      A row row *
        (normal ⬝ᵥ (A *ᵥ normal)) := by
  have hcs :=
    matrix_posDef_weighted_cauchy_schwarz
      A hA (Pi.single row 1) normal
  simpa only [single_one_dotProduct,
    mulVec_single_one, col_apply] using hcs

/-- If every entry of a positive-definite matrix is bounded by `M`,
then each product of two image coordinates is at most `M · cᵀAc`
in absolute value. -/
theorem matrix_posDef_image_pair_abs_le
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (normal : Fin n → ℝ)
    (hnormal : normal ≠ 0)
    (M : ℝ)
    (hentry : ∀ row column,
      |A row column| ≤ M)
    (row column : Fin n) :
    |(A *ᵥ normal) row *
        (A *ᵥ normal) column| ≤
      M * (normal ⬝ᵥ (A *ᵥ normal)) := by
  let image := A *ᵥ normal
  let q := normal ⬝ᵥ image
  have hq : 0 < q :=
    hA.dotProduct_mulVec_pos hnormal
  have hrowSq :=
    matrix_posDef_image_entry_sq_le_diagonal
      A hA normal row
  have hcolumnSq :=
    matrix_posDef_image_entry_sq_le_diagonal
      A hA normal column
  have hrowDiag : A row row ≤ M :=
    (le_abs_self _).trans (hentry row row)
  have hcolumnDiag : A column column ≤ M :=
    (le_abs_self _).trans
      (hentry column column)
  have hrowBound : image row ^ 2 ≤ M * q :=
    hrowSq.trans
      (mul_le_mul_of_nonneg_right hrowDiag hq.le)
  have hcolumnBound :
      image column ^ 2 ≤ M * q :=
    hcolumnSq.trans
      (mul_le_mul_of_nonneg_right
        hcolumnDiag hq.le)
  have hamgm :
      2 * |image row * image column| ≤
        image row ^ 2 + image column ^ 2 := by
    rw [abs_mul]
    have hsq :=
      sq_nonneg (|image row| - |image column|)
    nlinarith [sq_abs (image row),
      sq_abs (image column)]
  dsimp [q, image] at *
  nlinarith

/-- A central rank-one update with coefficient at most one and scale
at most two has entries bounded by four times the input entry bound. -/
theorem matrixRankOneShape_entry_abs_le
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (normal : Fin n → ℝ)
    (hnormal : normal ≠ 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ row column,
      |A row column| ≤ M)
    (coefficient factor : ℝ)
    (hcoefficient₀ : 0 ≤ coefficient)
    (hcoefficient₁ : coefficient ≤ 1)
    (hfactor₀ : 0 ≤ factor)
    (hfactor₂ : factor ≤ 2)
    (row column : Fin n) :
    |matrixRankOneShape A normal
        coefficient factor row column| ≤
      4 * M := by
  let image := A *ᵥ normal
  let q := normal ⬝ᵥ image
  have hq : 0 < q :=
    hA.dotProduct_mulVec_pos hnormal
  have hratio :
      0 ≤ coefficient / q :=
    div_nonneg hcoefficient₀ hq.le
  have hpair :
      |image row * image column| ≤ M * q :=
    matrix_posDef_image_pair_abs_le
      A hA normal hnormal M hentry row column
  have hcorrection :
      |coefficient / q * image row *
          image column| ≤ M := by
    calc
      |coefficient / q * image row *
          image column| =
        coefficient / q *
          |image row * image column| := by
        rw [mul_assoc, abs_mul,
          abs_of_nonneg hratio]
      _ ≤ coefficient / q * (M * q) :=
        mul_le_mul_of_nonneg_left hpair hratio
      _ = coefficient * M := by
        dsimp [q] at hq ⊢
        field_simp
      _ ≤ M := by
        nlinarith [mul_nonneg
          (sub_nonneg.mpr hcoefficient₁) hM]
  have hinside :
      |A row column -
          coefficient / q * image row *
            image column| ≤ 2 * M := by
    calc
      |A row column -
          coefficient / q * image row *
            image column| ≤
        |A row column| +
          |coefficient / q * image row *
            image column| := abs_sub _ _
      _ ≤ M + M :=
        add_le_add (hentry row column)
          hcorrection
      _ = 2 * M := by ring
  change
    |factor *
      (A row column -
        coefficient / q * image row *
          image column)| ≤ 4 * M
  rw [abs_mul, abs_of_nonneg hfactor₀]
  have hbound :
      factor *
          |A row column -
            coefficient / q * image row *
              image column| ≤
        2 * (2 * M) :=
    mul_le_mul hfactor₂ hinside
      (abs_nonneg _) (by norm_num)
  nlinarith

/-- The exact central-cut matrix has entries at most four times the
input entry bound in every permitted dimension. -/
theorem matrix_central_cut_shape_entry_abs_le_four
    {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (normal : Fin n → ℝ)
    (hnormal : normal ≠ 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ row column,
      |A row column| ≤ M)
    (row column : Fin n) :
    |matrixRankOneShape A normal
        (2 / ((n : ℝ) + 1))
        ((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2))
          row column| ≤ 4 * M := by
  have hd : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hdpos : (0 : ℝ) < n := by
    linarith
  have hcoeff₀ :
      0 ≤ 2 / ((n : ℝ) + 1) := by
    positivity
  have hcoeff₁ :
      2 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity :
      0 < (n : ℝ) + 1)).2
    linarith
  have hfactor₀ :
      0 ≤ (2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2) := by
    positivity
  have hfactor₂ :
      (2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2) ≤ 2 := by
    apply (div_le_iff₀ (by positivity :
      0 < 2 * (n : ℝ) ^ 2)).2
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hd)
      (by linarith : 0 ≤ (n : ℝ) + 2)]
  exact matrixRankOneShape_entry_abs_le
    A hA normal hnormal M hM hentry
    (2 / ((n : ℝ) + 1))
    ((2 * (n : ℝ) ^ 2 + 3) /
      (2 * (n : ℝ) ^ 2))
    hcoeff₀ hcoeff₁ hfactor₀ hfactor₂
    row column

end SymPlGH.Core
