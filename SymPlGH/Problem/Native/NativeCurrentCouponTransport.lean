module

public import SymPlGH.Problem.Native.NativeCurrentVacuumTransport
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The transported carrier at a nonzero whole coupon

If the whole coupon is nonzero, tensoring it with a current
cannot hide any of the current's range. Thus the two transported
current charts have the same normalized range projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Matrix Kronecker

variable {H G X Y : Type*} [Fintype H] [Fintype G] [Fintype Y]
  [DecidableEq G] [DecidableEq Y]

/-- A nonzero whole-map read through the second transported
current identifies the two currents on their original host cut. -/
theorem transportedCurrent_projection_eq
    (J K : Matrix H G ℂ) (jIso : Jᴴ*J = 1) (kIso : Kᴴ*K = 1)
    (T : Matrix Y X ℂ) (nonzero : T ≠ 0)
    (M : Matrix (G × Y) (G × X) ℂ)
    (read : J ⊗ₖ T = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * M) :
    J*Jᴴ = K*Kᴴ := by
  let P := K*Kᴴ
  have fixed : P*K = K := by
    change (K*Kᴴ)*K = K
    rw [Matrix.mul_assoc, kIso, Matrix.mul_one]
  have support : (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (J ⊗ₖ T) = J ⊗ₖ T := by
    rw [read, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, fixed, Matrix.one_mul]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at support
  obtain ⟨y,x,live⟩ : ∃ y x, T y x ≠ 0 := by
    by_contra! zero
    exact nonzero (Matrix.ext fun y x => zero y x)
  have range : P*J = J := by
    ext h g
    have entry := congrArg (fun B : Matrix (H × Y) (G × X) ℂ => B (h,y) (g,x)) support
    change (P*J) h g * T y x = J h g * T y x at entry
    exact mul_right_cancel₀ live entry
  let V := Kᴴ * J
  have chart : K*V = J := by
    change K * (Kᴴ * J) = J
    rwa [← Matrix.mul_assoc]
  have vIso : Vᴴ*V = 1 := by
    change (Kᴴ*J)ᴴ*(Kᴴ*J) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Jᴴ,
      ← Matrix.mul_assoc K Kᴴ J, range, jIso]
  have vCoiso : V*Vᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl G)).mp vIso
  calc
    J*Jᴴ = K * (V*Vᴴ) * Kᴴ := by
      rw [← chart, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [vCoiso, Matrix.mul_one]

end SymPlGH.TwoSorted
