module

public import SymPlGH.Problem.RedexDiskGluing
public import PlanarHom.PlaneDiskSquareMap

/-!
# The ambient chart of a measured round vertex disk

The radial normalization converts the model square to one
Euclidean disk, then places it at the original measured site
with the chosen common radius.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric RadialPottsAssemblyGeometry

/-- An ambient disk chart with the given physical centre and
radius measured by `rayLength`. -/
def roundVertexDiskChart (centre : Plane) {ρ : ℝ} (positive : 0 < ρ) : Plane ≃ₜ Plane :=
  (PlanarHom.DiskSquareMap.squareHomeomorph.symm.trans
    (Homeomorph.smulOfNeZero ρ positive.ne')).trans (Homeomorph.addLeft centre)

/-- Radius in the drawing reads the model norm times the
physical radius. -/
theorem roundVertexDiskChart_rayLength (centre : Plane) {ρ : ℝ} (positive : 0 < ρ) (x : Plane) :
    rayLength (roundVertexDiskChart centre positive x-centre) = ρ * ‖x‖ := by
  change rayLength (centre+ρ • PlanarHom.DiskSquareMap.roundMap x-centre) = _
  rw [add_sub_cancel_left,rayLength_smul,abs_of_pos positive,PlanarHom.DiskSquareMap.rayLength_roundMap]

/-- The closed model disk becomes the exact measured closed
vertex disk, with the original centre. -/
theorem homeomorphicClosedDisk_roundVertexDiskChart (centre : Plane) {ρ : ℝ} (positive : 0 < ρ) :
    homeomorphicClosedDisk (roundVertexDiskChart centre positive) =
      {x : Plane | rayLength (x-centre) ≤ ρ} := by
  let H := roundVertexDiskChart centre positive
  change H '' closedBall 0 1 = _
  ext x
  constructor
  · rintro ⟨y,inside,rfl⟩
    change rayLength (H y-centre) ≤ ρ
    rw [roundVertexDiskChart_rayLength]
    have small : ‖y‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using inside
    simpa only [mul_one] using mul_le_mul_of_nonneg_left small positive.le
  · intro fits
    have bound : ρ * ‖H.symm x‖ ≤ ρ := by
      rw [← roundVertexDiskChart_rayLength centre positive,H.apply_symm_apply]
      exact fits
    have small : ‖H.symm x‖ ≤ 1 := (mul_le_mul_iff_right₀ positive).mp (bound.trans_eq (mul_one ρ).symm)
    exact ⟨H.symm x,by simpa only [mem_closedBall,dist_zero_right] using small,H.apply_symm_apply x⟩

/-- Strict measured radius is exactly the open side of this
chart. -/
theorem interior_roundVertexDiskChart (centre : Plane) {ρ : ℝ} (positive : 0 < ρ) :
    interior (homeomorphicClosedDisk (roundVertexDiskChart centre positive)) =
      {x : Plane | rayLength (x-centre) < ρ} := by
  rw [homeomorphicClosedDisk_interior_eq]
  let H := roundVertexDiskChart centre positive
  change H '' ball 0 1 = _
  ext x
  constructor
  · rintro ⟨y,inside,rfl⟩
    change rayLength (H y-centre) < ρ
    rw [roundVertexDiskChart_rayLength]
    have small : ‖y‖ < 1 := by simpa only [mem_ball,dist_zero_right] using inside
    simpa only [mul_one] using mul_lt_mul_of_pos_left small positive
  · intro fits
    have bound : ρ * ‖H.symm x‖ < ρ := by
      rw [← roundVertexDiskChart_rayLength centre positive,H.apply_symm_apply]
      exact fits
    have small : ‖H.symm x‖ < 1 := (mul_lt_mul_iff_right₀ positive).mp (bound.trans_eq (mul_one ρ).symm)
    exact ⟨H.symm x,by simpa only [mem_ball,dist_zero_right] using small,H.apply_symm_apply x⟩

/-- The boundary of the round disk is exactly the original
measured radius equation. -/
theorem frontier_roundVertexDiskChart (centre : Plane) {ρ : ℝ} (positive : 0 < ρ) :
    frontier (homeomorphicClosedDisk (roundVertexDiskChart centre positive)) =
      {x : Plane | rayLength (x-centre) = ρ} := by
  rw [frontier,(homeomorphicClosedDisk_isCompact _).isClosed.closure_eq,
    interior_roundVertexDiskChart,homeomorphicClosedDisk_roundVertexDiskChart]
  ext x
  exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2),fun e => ⟨e.le,e.not_lt⟩⟩

end PlanarHom.MultiGraph
