module

public import SymPlGH.Core.Matrix.MatrixRankOneMargin
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Determinant of the central rank-one shape update

The exact central-cut shape is a scalar multiple of a rank-one
modification of the input matrix. Its determinant follows from
Mathlib's matrix determinant lemma.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- The determinant lemma for a rank-one matrix expressed directly
as an outer product. -/
theorem matrix_det_one_add_vecMulVec
    {R : Type*} [CommRing R]
    {n : ℕ} (left right : Fin n → R) :
    (1 + vecMulVec left right :
      Matrix (Fin n) (Fin n) R).det =
      1 + right ⬝ᵥ left := by
  rw [Matrix.vecMulVec_eq Unit left right]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow
    (ι := Unit) left right

/-- A central rank-one update has determinant multiplier
`1 - coefficient · q`, where `q = cᵀAc`. No inverse or
positive-definiteness premise is required for this algebraic identity. -/
theorem matrix_det_sub_rankOne
    {R : Type*} [CommRing R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (normal : Fin n → R) (coefficient : R) :
    let image := A *ᵥ normal
    let quadratic := normal ⬝ᵥ image
    (A -
        coefficient • vecMulVec image image).det =
      A.det * (1 - coefficient * quadratic) := by
  dsimp only
  let image := A *ᵥ normal
  have hfactor :
      A - coefficient • vecMulVec image image =
        A * (1 +
          vecMulVec (-coefficient • normal) image) := by
    calc
      A - coefficient • vecMulVec image image =
          A + (-coefficient) •
            vecMulVec image image := by
        simp [sub_eq_add_neg]
      _ = A +
          vecMulVec
            (A *ᵥ (-coefficient • normal))
            image := by
        rw [mulVec_smul, smul_vecMulVec]
      _ = A * (1 +
          vecMulVec (-coefficient • normal)
            image) := by
        rw [Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_vecMulVec]
  rw [hfactor, Matrix.det_mul,
    matrix_det_one_add_vecMulVec]
  have hdot :
      image ⬝ᵥ (-coefficient • normal) =
        -(coefficient * (normal ⬝ᵥ image)) := by
    rw [dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
    ring
  rw [hdot]
  ring

/-- Scaling the rank-one update multiplies its determinant by the
dimension-th power of the scale. -/
theorem matrix_det_scaled_sub_rankOne
    {R : Type*} [CommRing R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (normal : Fin n → R)
    (coefficient factor : R) :
    let image := A *ᵥ normal
    let quadratic := normal ⬝ᵥ image
    (factor •
        (A - coefficient •
          vecMulVec image image)).det =
      factor ^ n * A.det *
        (1 - coefficient * quadratic) := by
  dsimp only
  rw [Matrix.det_smul,
    matrix_det_sub_rankOne]
  simp only [Fintype.card_fin]
  ring

/-- The exact central-cut shape has determinant multiplier
`factor^n * (1 - coefficient)` when the cut quadratic form is nonzero. -/
theorem matrixRankOneShape_det
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (normal : Fin n → ℝ)
    (coefficient factor : ℝ)
    (hquadratic :
      normal ⬝ᵥ (A *ᵥ normal) ≠ 0) :
    (matrixRankOneShape A normal
        coefficient factor).det =
      factor ^ n * A.det *
        (1 - coefficient) := by
  let image := A *ᵥ normal
  let quadratic := normal ⬝ᵥ image
  have hmatrix :
      matrixRankOneShape A normal
          coefficient factor =
        factor •
          (A - (coefficient / quadratic) •
            vecMulVec image image) := by
    ext row column
    simp [matrixRankOneShape,
      Matrix.vecMulVec_apply,
      Matrix.smul_apply]
    dsimp [quadratic, image]
    ring_nf
    simp
  rw [hmatrix, Matrix.det_smul]
  rw [matrix_det_sub_rankOne]
  have hcancel :
      coefficient / quadratic * quadratic =
        coefficient := by
    exact div_mul_cancel₀ coefficient hquadratic
  rw [hcancel]
  simp only [Fintype.card_fin]
  ring

/-- The exact central-cut determinant decreases by a dimension-uniform
factor despite the rational inflation of the shape matrix. -/
theorem matrix_central_cut_det_factor_le_gap
    {n : ℕ} (hn : 2 ≤ n) :
    ((2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2)) ^ n *
      (1 - 2 / ((n : ℝ) + 1)) ≤
        1 - 1 / (4 * (n : ℝ)) := by
  let d : ℝ := n
  let x : ℝ := 3 / (2 * d)
  have hd : 2 ≤ d := by
    dsimp [d]
    exact_mod_cast hn
  have hdpos : 0 < d := by linarith
  have hdsq : 0 < 2 * d ^ 2 := by positivity
  have hsmall : 0 ≤ 3 / (2 * d ^ 2) := by positivity
  have hxnonneg : 0 ≤ x := by dsimp [x]; positivity
  have hxlt : x < 2 := by
    dsimp [x]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * d)).2
    nlinarith
  have hbase :
      1 + 3 / (2 * d ^ 2) ≤
        Real.exp (3 / (2 * d ^ 2)) := by
    simpa [add_comm] using
      Real.add_one_le_exp (3 / (2 * d ^ 2))
  have hpow :
      (1 + 3 / (2 * d ^ 2)) ^ n ≤
        Real.exp x := by
    calc
      (1 + 3 / (2 * d ^ 2)) ^ n ≤
          (Real.exp (3 / (2 * d ^ 2))) ^ n := by
        gcongr
      _ = Real.exp (d *
          (3 / (2 * d ^ 2))) := by
        rw [← Real.exp_natCast_mul]
      _ = Real.exp x := by
        congr 1
        dsimp [x]
        field_simp
  have hfactor :
      (2 * d ^ 2 + 3) / (2 * d ^ 2) =
        1 + 3 / (2 * d ^ 2) := by
    field_simp
  have hshrink :
      0 ≤ 1 - 2 / (d + 1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < d + 1)).2
    linarith
  have hrat :
      (2 + x) / (2 - x) *
          (1 - 2 / (d + 1)) ≤
            1 - 1 / (4 * d) := by
    have hden : 0 < 2 - x := by linarith
    have hdplus : 0 < d + 1 := by linarith
    have hrewrite :
        1 - 2 / (d + 1) =
          (d - 1) / (d + 1) := by
      field_simp
      ring
    rw [hrewrite]
    rw [div_mul_eq_mul_div]
    rw [show
        (2 + x) * ((d - 1) / (d + 1)) /
            (2 - x) =
          ((2 + x) * (d - 1)) /
            ((d + 1) * (2 - x)) from by
      field_simp]
    rw [show 1 - 1 / (4 * d) =
        (4 * d - 1) / (4 * d) from by
      field_simp]
    apply (div_le_div_iff₀
      (mul_pos hdplus hden)
      (by positivity : 0 < 4 * d)).2
    have hxmul : x * d = 3 / 2 := by
      dsimp [x]
      field_simp
    have hxmul2 : x * d ^ 2 = (3 / 2) * d := by
      calc
        x * d ^ 2 = (x * d) * d := by ring
        _ = (3 / 2) * d := by rw [hxmul]
    nlinarith
  calc
    ((2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2)) ^ n *
        (1 - 2 / ((n : ℝ) + 1)) =
      (1 + 3 / (2 * d ^ 2)) ^ n *
        (1 - 2 / (d + 1)) := by rw [← hfactor]
    _ ≤ Real.exp x *
        (1 - 2 / (d + 1)) :=
      mul_le_mul_of_nonneg_right hpow hshrink
    _ ≤ (2 + x) / (2 - x) *
        (1 - 2 / (d + 1)) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_two_add_div_two_sub hxnonneg hxlt)
        hshrink
    _ ≤ 1 - 1 / (4 * d) := hrat

/-- The exact central-cut shape has strictly smaller determinant
than the input positive-definite shape. -/
theorem matrix_central_cut_det_factor_lt_one
    {n : ℕ} (hn : 2 ≤ n) :
    ((2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2)) ^ n *
      (1 - 2 / ((n : ℝ) + 1)) < 1 := by
  have hgap := matrix_central_cut_det_factor_le_gap hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hpositive : 0 < 1 / (4 * (n : ℝ)) := by positivity
  linarith

end SymPlGH.Core
