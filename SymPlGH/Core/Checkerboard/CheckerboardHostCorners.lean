module

public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The rank-one host corners of the checkerboard compiler

A host factor is a coordinate projection or the normalized
projection onto a Hadamard column. The four-corner word and the
two free payloads of a bigon retain their exact raw trace scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {K : Type*} [Field K] [StarRing K]

abbrev CheckerboardHostCorners.e (x : C) : C → K := Pi.single x 1
open CheckerboardHostCorners

/-- The coordinate corner of the left shore. -/
def checkerboardRowProjection (x : C) : Matrix C C K :=
  Matrix.vecMulVec (e x) (e x)

/-- The right-shore corner in the original host coordinates. -/
def checkerboardColumnProjection (H : Matrix C C K) (y : C) : Matrix C C K :=
  (Fintype.card C : K)⁻¹ • Matrix.vecMulVec (H.col y) (star (H.col y))

omit [Fintype C] [StarRing K] in
/-- The row projection at `x` is the coordinate projection onto `x`. -/
theorem checkerboardRowProjection_apply (x a b : C) :
    checkerboardRowProjection (K := K) x a b = if a = x ∧ b = x then 1 else 0 := by
  unfold checkerboardRowProjection
  simp only [Matrix.vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all

omit [DecidableEq C] in
/-- The column projection at `y` has entries `H a y * conj (H b y)` divided by the number of
    colours. -/
theorem checkerboardColumnProjection_apply (H : Matrix C C K) (y a b : C) :
    checkerboardColumnProjection H y a b = (Fintype.card C : K)⁻¹ * (H a y * star (H b y)) := rfl

omit [DecidableEq C] [StarRing K] in
theorem outer_mul_outer (u v w z : C → K) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem column_mul_row (H : Matrix C C K) (x y : C) :
    checkerboardColumnProjection H y * checkerboardRowProjection x =
      ((Fintype.card C : K)⁻¹ * star (H x y)) • Matrix.vecMulVec (H.col y) (e x) := by
  rw [checkerboardColumnProjection, checkerboardRowProjection, Matrix.smul_mul,
    outer_mul_outer, dotProduct_single_one, smul_smul]
  rfl

theorem row_mul_column (H : Matrix C C K) (x y : C) :
    checkerboardRowProjection x * checkerboardColumnProjection H y =
      ((Fintype.card C : K)⁻¹ * H x y) • Matrix.vecMulVec (e x) (star (H.col y)) := by
  rw [checkerboardColumnProjection, checkerboardRowProjection, Matrix.mul_smul,
    outer_mul_outer, single_one_dotProduct, smul_smul]
  rfl

/-- The four-corner host word reduces with precisely the
checkerboard source coefficient, at free corners. -/
theorem checkerboardFourCorners {H : Matrix C C K} (hadamard : H.IsHadamard)
    (x z y b : C) :
    checkerboardColumnProjection H y * checkerboardRowProjection b *
        checkerboardColumnProjection H z * checkerboardRowProjection x =
      checkerboardSourceCrossing H (x, z) (y, b) •
        (checkerboardColumnProjection H y * checkerboardRowProjection x) := by
  rw [Matrix.mul_assoc (checkerboardColumnProjection H y * checkerboardRowProjection b),
    column_mul_row H b y, column_mul_row H x z, column_mul_row H x y,
    Matrix.smul_mul, Matrix.mul_smul, outer_mul_outer, single_one_dotProduct]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.col_apply,
    checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply,
    star_mul, star_star]
  calc
    _ = (H x y * star (H x y)) * _ := by
      rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem x y), one_mul]
    _ = _ := by ring

omit [DecidableEq C] [StarRing K] in
theorem trace_outer_mul (u v : C → K) (A : Matrix C C K) :
    (Matrix.vecMulVec u v * A).trace = v ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-- The bigon identity keeps both payload matrices arbitrary,
so a computation can contract them with the same outside tensor. -/
theorem checkerboardBigonTrace {H : Matrix C C K} (hadamard : H.IsHadamard)
    (x y : C) (A B : Matrix C C K) :
    (checkerboardRowProjection x * checkerboardColumnProjection H y * A).trace *
        (checkerboardColumnProjection H y * checkerboardRowProjection x * B).trace =
      (Fintype.card C : K)⁻¹ *
        (checkerboardColumnProjection H y * A * checkerboardRowProjection x * B).trace := by
  rw [row_mul_column H x y, column_mul_row H x y, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, trace_outer_mul, trace_outer_mul]
  have joined :
      (checkerboardColumnProjection H y * A * checkerboardRowProjection x * B).trace =
        (Fintype.card C : K)⁻¹ *
          ((star (H.col y) ⬝ᵥ (A *ᵥ e x)) * (e x ⬝ᵥ (B *ᵥ H.col y))) := by
    rw [checkerboardColumnProjection, checkerboardRowProjection, Matrix.smul_mul,
      Matrix.vecMulVec_mul, Matrix.smul_mul, outer_mul_outer, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, trace_outer_mul,
      ← dotProduct_mulVec]
    rfl
  rw [joined]
  simp only [smul_eq_mul]
  calc
    _ = (H x y * star (H x y)) * ((Fintype.card C : K)⁻¹ *
        ((Fintype.card C : K)⁻¹ * ((star (H.col y) ⬝ᵥ (A *ᵥ e x)) *
          (e x ⬝ᵥ (B *ᵥ H.col y))))) := by ring
    _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem x y), one_mul]

/-- The trace of the product of a row projection and a column projection of a Hadamard matrix is
    the inverse number of colours. -/
theorem checkerboardTwoCornersTrace {H : Matrix C C K} (hadamard : H.IsHadamard) (x y : C) :
    (checkerboardRowProjection x * checkerboardColumnProjection H y).trace = (Fintype.card C : K)⁻¹ := by
  rw [row_mul_column H x y, Matrix.trace_smul, Matrix.trace_vecMulVec, single_one_dotProduct]
  simp only [smul_eq_mul, Pi.star_apply, Matrix.col_apply, mul_assoc]
  rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem x y), mul_one]

end SymPlGH.CopyPartition
