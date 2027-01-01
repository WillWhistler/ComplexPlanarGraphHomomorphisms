module

public import SymPlGH.Core.Matrix.MatrixInnerCubeDeterminant
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldDetStopping

/-!
# Stopping bound from a preserved inner cube

The geometric hypothesis states that the inverse-quadratic
ellipsoid represented by a typed state contains one fixed
axis-aligned cube. This supplies a determinant floor. The
guarded-fold contraction then bounds the number of nonzero cuts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open Matrix

/-- The real ellipsoid represented by a typed rational state contains
the coordinate cube with the supplied center and radius. -/
def RationalEllipsoidTypedState.ContainsInnerCube
    {n : ℕ} (state : RationalEllipsoidTypedState n)
    (boxCenter : Fin n → ℝ) (radius : ℝ) : Prop :=
  ∀ point : Fin n → ℝ,
    (∀ index,
      |point index - boxCenter index| ≤ radius) →
    star (point - fun index => (state.1 index : ℝ)) ⬝ᵥ
      ((fun row column : Fin n =>
        (state.2 row column : ℝ))⁻¹ *ᵥ
        (point - fun index => (state.1 index : ℝ))) ≤ 1

/-- A fixed inner cube in the final guarded state rules out
`8nt` cuts whenever its determinant floor exceeds `2⁻ᵗ`. -/
theorem rationalEllipsoidGuardedTypedFold_identity_length_lt_of_inner_cube
    (n t : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (boxCenter : Fin n → ℝ)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (hcube :
      (rationalEllipsoidGuardedTypedFold
        (fun _ => 0,
          (1 : Matrix (Fin n) (Fin n) ℚ))
        [] normals).ContainsInnerCube
          boxCenter radius)
    (hthreshold :
      (1 / 2 : ℝ) ^ t < radius ^ (2 * n)) :
    normals.length < (8 * n) * t := by
  let result :=
    rationalEllipsoidGuardedTypedFold
      (fun _ => 0,
        (1 : Matrix (Fin n) (Fin n) ℚ))
      [] normals
  have hshape :=
    (rationalEllipsoidGuardedTypedFold_identity_shape
      n normals hn hnormals).1
  have hdet :
      radius ^ (2 * n) ≤
        Matrix.det
          (fun row column : Fin n =>
            (result.2 row column : ℝ)) := by
    exact matrix_det_ge_radius_pow_of_inner_cube
      (fun row column : Fin n =>
        (result.2 row column : ℝ))
      hshape
      (fun index => (result.1 index : ℝ))
      boxCenter radius hradius hcube
  exact
    rationalEllipsoidGuardedTypedFold_identity_length_lt_of_det_gt
      n t normals hn hnormals
      (hthreshold.trans_le hdet)

/-- If the same inner cube is present after every consumed prefix,
the complete nonzero-cut schedule has the same stopping bound. -/
theorem rationalEllipsoidGuardedTypedFold_identity_length_lt_of_prefix_inner_cube
    (n t : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (boxCenter : Fin n → ℝ)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (hprefix : ∀ consumed remaining,
      normals = consumed ++ remaining →
      (rationalEllipsoidGuardedTypedFold
        (fun _ => 0,
          (1 : Matrix (Fin n) (Fin n) ℚ))
        [] consumed).ContainsInnerCube
          boxCenter radius)
    (hthreshold :
      (1 / 2 : ℝ) ^ t < radius ^ (2 * n)) :
    normals.length < (8 * n) * t := by
  exact
    rationalEllipsoidGuardedTypedFold_identity_length_lt_of_inner_cube
      n t normals hn hnormals boxCenter radius hradius
      (hprefix normals [] (by simp)) hthreshold

/-- One extra dyadic exponent places the contraction threshold
strictly below the determinant floor of a cube whose radius is at
least `2⁻ᴱ`. -/
theorem ellipsoid_dyadic_radius_pow_threshold
    (n E : ℕ) (radius : ℝ)
    (hradius : (1 / 2 : ℝ) ^ E ≤ radius) :
    (1 / 2 : ℝ) ^ (2 * n * E + 1) <
      radius ^ (2 * n) := by
  let base : ℝ := 1 / 2
  have hbase : 0 < base := by
    dsimp [base]
    norm_num
  have hbase_lt : base < 1 := by
    dsimp [base]
    norm_num
  have hpow :
      0 < (base ^ E) ^ (2 * n) :=
    pow_pos (pow_pos hbase E) (2 * n)
  have hpower :
      2 * n * E = E * (2 * n) := by
    ac_rfl
  change base ^ (2 * n * E + 1) <
    radius ^ (2 * n)
  calc
    base ^ (2 * n * E + 1) =
        (base ^ E) ^ (2 * n) * base := by
      rw [hpower, pow_succ, pow_mul]
    _ < (base ^ E) ^ (2 * n) := by
      nlinarith
    _ ≤ radius ^ (2 * n) := by
      gcongr

/-- A supplied dyadic lower bound on the persistent inner-cube
radius gives an explicit polynomial cut-count bound. -/
theorem rationalEllipsoidGuardedTypedFold_identity_length_lt_of_dyadic_inner_cube
    (n E : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (boxCenter : Fin n → ℝ)
    (radius : ℝ)
    (hradius : (1 / 2 : ℝ) ^ E ≤ radius)
    (hprefix : ∀ consumed remaining,
      normals = consumed ++ remaining →
      (rationalEllipsoidGuardedTypedFold
        (fun _ => 0,
          (1 : Matrix (Fin n) (Fin n) ℚ))
        [] consumed).ContainsInnerCube
          boxCenter radius) :
    normals.length <
      (8 * n) * (2 * n * E + 1) := by
  have hradius₀ : 0 ≤ radius :=
    (pow_nonneg (by norm_num) E).trans hradius
  exact
    rationalEllipsoidGuardedTypedFold_identity_length_lt_of_prefix_inner_cube
      n (2 * n * E + 1) normals hn hnormals
      boxCenter radius hradius₀ hprefix
      (ellipsoid_dyadic_radius_pow_threshold
        n E radius hradius)

end SymPlGH.Bridge
