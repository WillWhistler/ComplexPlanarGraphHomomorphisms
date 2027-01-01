module

public import SymPlGH.Problem.ThetaRayOrder

/-!
# Connected radial sectors in an actual small disk

Cayley coordinates at one rim ray turn the other ray into a
single real cut. The two ranges of heights give connected sets
of points at radii strictly between zero and the disk radius.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry Set

/-- The moved pole has the prescribed height. -/
theorem height_poleAtHeight {p : Plane} (hp : rayLength p = 1) (h : ℝ) :
    height p (poleAtHeight p h) = h := by
  unfold height poleAtHeight
  rw [rotate_unrotate hp,halfPlaneMap_diskMap _ (show (0 : ℝ) ≤ 0 from le_rfl)]

/-- The moved pole differs from the old pole. -/
theorem poleAtHeight_ne_pole {p : Plane} (hp : rayLength p = 1) (h : ℝ) : poleAtHeight p h ≠ p := by
  intro impossible
  have read := congrArg (rotate p) impossible
  rw [poleAtHeight,rotate_unrotate hp,rotate_pole hp] at read
  exact PlanarityCircleCrossing.diskMap_boundary_ne_pole h read

/-- Recover a nonzero displacement from its direction and radius. -/
theorem rayLength_smul_circleRay {v : Plane} (nonzero : v ≠ 0) : rayLength v • circleRay v = v := by
  have scale := (rayLength_pos_of_ne_zero nonzero).ne'
  apply Prod.ext <;> simp [circleRay,scale,div_eq_mul_inv,mul_left_comm]

/-- A strictly positive displacement of a unit ray reads that ray. -/
theorem circleRay_smul_of_unit (a : Plane) {r : ℝ} (positive : 0 < r) (unit : rayLength a = 1) :
    circleRay (r • a) = a := by
  unfold circleRay
  rw [rayLength_smul,abs_of_pos positive,unit,mul_one]
  apply Prod.ext <;> simp [positive.ne']

end PlanarHom.CirclePoleChart
