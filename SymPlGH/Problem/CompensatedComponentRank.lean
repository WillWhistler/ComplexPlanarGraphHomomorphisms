module

public import SymPlGH.Problem.CompensatedCubeCurvature
public import PlanarHom.BooleanFamilyPosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full rank of a compensated cube Gram component

After the curvature comparison the phase is a unitary diagonal
gauge. The modulus tensor has invertible two-state factors, so the
representative Gram has full rank on this component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Matrix

private theorem cubeModulusTensor_det_ne_zero {d : ℕ} (ρ : Fin d → ℝ)
    (positive : ∀ i, 0 < ρ i) (contract : ∀ i, ρ i < 1) :
    Matrix.det (fun (x y : Cube d) => (PlanarHom.Boolean.tensor ρ x y : ℂ)) ≠ 0 := by
  let factors (i : Fin d) : Matrix Bool Bool ℝ := fun x y => PlanarHom.Boolean.W (ρ i) x y
  have posDefFactor (i : Fin d) : (factors i).PosDef := by
    have form : factors i = PlanarHom.BooleanPDNormalization.normalForm 1 (ρ i) := by
      ext x y
      cases x <;> cases y <;> simp [factors, PlanarHom.Boolean.W,
        PlanarHom.BooleanPDNormalization.normalForm]
    rw [form]
    have square : (ρ i) ^ 2 < 1 := by
      have gt : 0 < (1 - ρ i) * (1 + ρ i) :=
        mul_pos (sub_pos.mpr (contract i)) (by linarith [positive i])
      nlinarith
    exact PlanarHom.BooleanFamilyPosDef.normalForm_posDef _ _ zero_lt_one square
  let T := PlanarHom.CubeTensorExponential.tensor factors
  have hT := PlanarHom.BooleanLogPositivity.tensor_posDef factors posDefFactor
  have detLive : T.det ≠ 0 := hT.det_pos.ne'
  change (Complex.ofRealHom.mapMatrix T).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero Complex.ofRealHom).mpr detLive

/-- A representative Gram with positive contracting cube modulus
has nonzero determinant when its phase obeys the interval law. -/
theorem phasedCubeModulus_det_ne_zero_of_intervalLaw {d : ℕ}
    (N : Matrix (Cube d) (Cube d) ℂ) (ρ : Fin d → ℝ) (phase : Cube d → Cube d → ℂ)
    (positive : ∀ i, 0 < ρ i) (contract : ∀ i, ρ i < 1)
    (decompose : ∀ x y, N x y = phase x y * (PlanarHom.Boolean.tensor ρ x y : ℂ))
    (unit : ∀ x y, ‖phase x y‖ = 1)
    (hermitian : ∀ x y, phase y x = star (phase x y))
    (compose : ∀ x y z, InCubeInterval x z y → phase x y = phase x z * phase z y) :
    N.det ≠ 0 := by
  classical
  obtain ⟨gauge, gaugeUnit, phase_eq⟩ := cubePhase_coboundary_of_intervalLaw
    phase unit hermitian compose
  let T : Matrix (Cube d) (Cube d) ℂ := fun x y => (PlanarHom.Boolean.tensor ρ x y : ℂ)
  let L := Matrix.diagonal gauge
  let R := Matrix.diagonal (fun y => star (gauge y))
  have gaugeLive (x : Cube d) : gauge x ≠ 0 := by
    intro zero
    have h := gaugeUnit x
    rw [zero, norm_zero] at h
    exact zero_ne_one h
  have LeftLive : L.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun x _ => gaugeLive x)
  have RightLive : R.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun x _ => star_ne_zero.mpr (gaugeLive x))
  have table : N = L * T * R := by
    ext x y
    change N x y = (Matrix.diagonal gauge * T * Matrix.diagonal (fun y => star (gauge y))) x y
    rw [decompose, phase_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change _ = gauge x * (PlanarHom.Boolean.tensor ρ x y : ℂ) * star (gauge y)
    ac_rfl
  rw [table, Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero LeftLive (cubeModulusTensor_det_ne_zero ρ positive contract)) RightLive

end SymPlGH.TwoSorted
