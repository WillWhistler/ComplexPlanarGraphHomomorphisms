module

public import SymPlGH.Core.Matrix.MatrixDeterminantMargin
public import Mathlib.Tactic

/-!
# Determinant bounds from an inner coordinate cube

An ellipsoid that contains a coordinate cube has a determinant lower
bound. The spectral argument uses each unit eigenvector as a cube
test vector; it avoids volume and measure theory.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Opposite translations cancel the mixed terms in a quadratic
form, independently of matrix symmetry. -/
theorem matrix_quadratic_add_sub_sum
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (offset vector : Fin n → ℝ) :
    (star (offset + vector) ⬝ᵥ
        (B *ᵥ (offset + vector))) +
      (star (offset - vector) ⬝ᵥ
        (B *ᵥ (offset - vector))) =
      2 * (star offset ⬝ᵥ (B *ᵥ offset)) +
        2 * (star vector ⬝ᵥ (B *ᵥ vector)) := by
  simp only [star_trivial, mulVec_add, mulVec_sub,
    add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub]
  ring

/-- Positivity removes the displacement between a cube's center
and an ellipsoid's center. -/
theorem matrix_centered_cube_of_shifted_cube
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (offset : Fin n → ℝ)
    (radius : ℝ)
    (hcube : ∀ vector : Fin n → ℝ,
      (∀ index, |vector index| ≤ radius) →
      star (offset + vector) ⬝ᵥ
          (B *ᵥ (offset + vector)) ≤ 1 ∧
        star (offset - vector) ⬝ᵥ
          (B *ᵥ (offset - vector)) ≤ 1) :
    ∀ vector : Fin n → ℝ,
      (∀ index, |vector index| ≤ radius) →
      star vector ⬝ᵥ (B *ᵥ vector) ≤ 1 := by
  intro vector hvector
  have hboth := hcube vector hvector
  have hoffset :=
    hB.posSemidef.dotProduct_mulVec_nonneg offset
  have hsum := matrix_quadratic_add_sub_sum
    B offset vector
  nlinarith

/-- If the quadratic unit sublevel set of a positive matrix contains
the coordinate cube of radius `radius`, its determinant obeys the
corresponding reciprocal bound. -/
theorem matrix_det_mul_radius_pow_le_one_of_cube
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (radius : ℝ) (hradius : 0 ≤ radius)
    (hcube : ∀ vector : Fin n → ℝ,
      (∀ index, |vector index| ≤ radius) →
      star vector ⬝ᵥ (B *ᵥ vector) ≤ 1) :
    B.det * (radius ^ 2) ^ n ≤ 1 := by
  let hHermitian := hB.isHermitian
  have heigen (index : Fin n) :
      radius ^ 2 * hHermitian.eigenvalues index ≤ 1 := by
    let vector : Fin n → ℝ :=
      ⇑(hHermitian.eigenvectorBasis index)
    have hunit :
        (∑ i : Fin n, vector i ^ 2) = 1 := by
      have hnorm :=
        hHermitian.eigenvectorBasis.orthonormal.1 index
      have hnormSq :=
        EuclideanSpace.norm_sq_eq
          (hHermitian.eigenvectorBasis index)
      rw [hnorm] at hnormSq
      simpa only [vector, one_pow,
        Real.norm_eq_abs, sq_abs] using hnormSq.symm
    have hcoord (i : Fin n) :
        |vector i| ≤ 1 := by
      have hsquare : vector i ^ 2 ≤ 1 := by
        calc
          vector i ^ 2 ≤
              ∑ j : Fin n, vector j ^ 2 := by
            exact Finset.single_le_sum
              (fun j _ => sq_nonneg (vector j))
              (Finset.mem_univ i)
          _ = 1 := hunit
      exact abs_le_of_sq_le_sq
        (by simpa using hsquare) (by norm_num)
    let test : Fin n → ℝ :=
      radius • vector
    have htest : ∀ i, |test i| ≤ radius := by
      intro i
      dsimp [test, Pi.smul_apply]
      rw [abs_mul, abs_of_nonneg hradius]
      nlinarith [hcoord i]
    have hvalue :
        star vector ⬝ᵥ (B *ᵥ vector) =
          hHermitian.eigenvalues index := by
      simpa [vector, dotProduct] using
        (hHermitian.eigenvalues_eq index).symm
    have hscale :
        star test ⬝ᵥ (B *ᵥ test) =
          radius ^ 2 *
            (star vector ⬝ᵥ (B *ᵥ vector)) := by
      simp only [test, star_trivial, mulVec_smul,
        smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    simpa only [hscale, hvalue] using
      hcube test htest
  rw [hHermitian.det_eq_prod_eigenvalues]
  have hprod :
      ∏ i : Fin n,
          radius ^ 2 * hHermitian.eigenvalues i ≤
        ∏ _i : Fin n, (1 : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (sq_nonneg _)
        (hB.posSemidef.eigenvalues_nonneg i)
    · intro i _
      exact heigen i
  simpa only [Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin,
    Finset.prod_const_one, one_pow,
    mul_comm, RCLike.ofReal_real_eq_id,
    id_eq] using hprod

/-- A positive shape whose inverse ellipsoid contains the centered
coordinate cube of radius `radius` has determinant at least the
square of that radius to the ambient dimension. -/
theorem matrix_det_ge_radius_pow_of_inverse_cube
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (radius : ℝ) (hradius : 0 ≤ radius)
    (hcube : ∀ vector : Fin n → ℝ,
      (∀ index, |vector index| ≤ radius) →
      star vector ⬝ᵥ (A⁻¹ *ᵥ vector) ≤ 1) :
    radius ^ (2 * n) ≤ A.det := by
  have hbound :=
    matrix_det_mul_radius_pow_le_one_of_cube
      A⁻¹ hA.inv radius hradius hcube
  have hdetPos : 0 ≤ A.det := hA.det_pos.le
  have hdetUnit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hdet : A⁻¹.det * A.det = 1 :=
    A.det_nonsing_inv_mul_det hdetUnit
  calc
    radius ^ (2 * n) =
        (A⁻¹.det * A.det) *
          (radius ^ 2) ^ n := by
      rw [hdet, one_mul, pow_mul]
    _ = (A⁻¹.det * (radius ^ 2) ^ n) *
          A.det := by ring
    _ ≤ 1 * A.det :=
      mul_le_mul_of_nonneg_right hbound hdetPos
    _ = A.det := one_mul _

/-- An inverse-quadratic ellipsoid containing a coordinate cube has
determinant at least `radius^(2*n)`, even when their centers differ. -/
theorem matrix_det_ge_radius_pow_of_inner_cube
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef)
    (ellipsoidCenter boxCenter : Fin n → ℝ)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (hcube : ∀ point : Fin n → ℝ,
      (∀ index,
        |point index - boxCenter index| ≤ radius) →
      star (point - ellipsoidCenter) ⬝ᵥ
        (A⁻¹ *ᵥ (point - ellipsoidCenter)) ≤ 1) :
    radius ^ (2 * n) ≤ A.det := by
  apply matrix_det_ge_radius_pow_of_inverse_cube
    A hA radius hradius
  apply matrix_centered_cube_of_shifted_cube
    A⁻¹ hA.inv (boxCenter - ellipsoidCenter)
    radius
  intro vector hvector
  constructor
  · have hpoint :
        ∀ index,
          |(boxCenter + vector) index -
            boxCenter index| ≤ radius := by
      intro index
      simpa [Pi.add_apply] using hvector index
    have heq :
        (boxCenter + vector) - ellipsoidCenter =
          (boxCenter - ellipsoidCenter) +
            vector := by
      ext index
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [← heq]
    exact hcube _ hpoint
  · have hpoint :
        ∀ index,
          |(boxCenter - vector) index -
            boxCenter index| ≤ radius := by
      intro index
      simpa [Pi.sub_apply, abs_neg] using
        hvector index
    have heq :
        (boxCenter - vector) - ellipsoidCenter =
          (boxCenter - ellipsoidCenter) -
            vector := by
      ext index
      simp only [Pi.sub_apply]
      ring
    rw [← heq]
    exact hcube _ hpoint

end SymPlGH.Core
