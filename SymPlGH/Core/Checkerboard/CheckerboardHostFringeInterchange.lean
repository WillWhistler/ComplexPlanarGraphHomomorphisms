module

public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The whole fringe interchange in the checkerboard host

The two orderings of the host product use the original row and
column corners. The adjoint source crossing converts their
coefficient tables and yields the exact open two-fringe identity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {K : Type*} [Field K] [StarRing K]

local notation "P" => checkerboardRowProjection (K := K)
local notation "Q" => checkerboardColumnProjection
local notation "q" => (Fintype.card C : K)

/-- First the row corner, then the column corner. The output
is the two original host coordinates of the full product. -/
def checkerboardHostLR (H : Matrix C C K) : Matrix (C × C) (C × C) K :=
  fun out pair => (P pair.1 * Q H pair.2) out.1 out.2

/-- The same host, with the column corner followed by the row corner. -/
def checkerboardHostRL (H : Matrix C C K) : Matrix (C × C) (C × C) K :=
  fun out pair => (Q H pair.1 * P pair.2) out.1 out.2

private theorem row_column_entry (H : Matrix C C K) (x y a b : C) :
    (P x * Q H y) a b = if a = x then q⁻¹ * (H x y * star (H b y)) else 0 := by
  by_cases exactRow : a = x
  · subst a
    simp [Matrix.mul_apply,checkerboardRowProjection_apply,checkerboardColumnProjection_apply,ite_mul]
  · simp [Matrix.mul_apply,checkerboardRowProjection_apply,exactRow]

private theorem column_row_entry (H : Matrix C C K) (x y a b : C) :
    (Q H y * P x) a b = if b = x then q⁻¹ * (H a y * star (H x y)) else 0 := by
  by_cases exactColumn : b = x
  · subst b
    simp [Matrix.mul_apply,checkerboardRowProjection_apply,checkerboardColumnProjection_apply,mul_ite]
  · simp [Matrix.mul_apply,checkerboardRowProjection_apply,exactColumn]

/-- The adjoint of the literal source crossing turns the original
column-row host product into the original row-column product. -/
theorem checkerboardHostLR_eq_mul_sourceAdjoint {H : Matrix C C K}
    (hadamard : H.IsHadamard) (live : q ≠ 0) :
    checkerboardHostLR H = checkerboardHostRL H * (checkerboardSourceCrossing H)ᴴ := by
  ext ⟨a,b⟩ ⟨x,z⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change (P x * Q H z) a b =
    ∑ y : C, ∑ t : C, (Q H y * P t) a b * star (checkerboardSourceCrossing H (x,z) (y,t))
  have atColumn (y : C) :
      (∑ t : C, (Q H y * P t) a b * star (checkerboardSourceCrossing H (x,z) (y,t))) =
        (q⁻¹ * (H a y * star (H b y))) * star (checkerboardSourceCrossing H (x,z) (y,b)) := by
    rw [Finset.sum_eq_single b]
    · rw [column_row_entry,ite_eq_left rfl]
    · intro t _ different
      rw [column_row_entry,ite_eq_right (Ne.symm different),zero_mul]
    · simp
  simp only [row_column_entry,atColumn]
  have term (y : C) : (q⁻¹ * (H a y * star (H b y))) *
      star (checkerboardSourceCrossing H (x,z) (y,b)) =
      (q⁻¹*q⁻¹) * (H x z * star (H b z)) * (H a y * star (H x y)) := by
    simp only [checkerboardSourceCrossing,Matrix.of_apply,checkerboardEncoderPhase_apply,
      star_mul,star_star,star_inv₀,star_natCast]
    calc
      _ = ((q⁻¹*q⁻¹) * (H x z * star (H b z)) * (H a y * star (H x y))) *
        (H b y * star (H b y)) := by ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem b y),mul_one]
  have orthogonal : (∑ y, H a y * star (H x y)) = if a = x then q else 0 := by
    have row := congrFun (congrFun hadamard.mul_conjTranspose a) x
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,mul_ite,mul_one,mul_zero] using row
  simp_rw [term]
  rw [← Finset.mul_sum,orthogonal]
  by_cases equal : a = x
  · simp only [equal,ite_true]
    symm
    calc
      _ = ((q⁻¹*q⁻¹) * q) * (H x z * star (H b z)) := by ring
      _ = _ := by rw [mul_assoc q⁻¹ q⁻¹ q, inv_mul_cancel₀ live,mul_one]
  · simp [equal]

variable {V W : Type*} [Fintype W] [DecidableEq W]

end SymPlGH.CopyPartition
