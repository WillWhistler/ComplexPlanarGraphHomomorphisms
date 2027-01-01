module

public import SymPlGH.Problem.Arc.ArcSweepRectangularTangency

/-!
# The two marked halves of a wire window

The horizontal physical wire remains on the common frontier.
The two open halves are disjoint and miss all physical support
when the original window contains just the marked wire.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric

def halfOffset (upper : Bool) : ℝ := if upper then 1/2 else -1/2

/-- The exact lower or upper half disk of the same marked
window chart. -/
def halfChart (H : Plane ≃ₜ Plane) (upper : Bool) : Plane ≃ₜ Plane :=
  ((Homeomorph.refl ℝ).prodCongr (affineHomeomorph (1/2 : ℝ) (halfOffset upper) (by norm_num))).trans H

private theorem halfChart_norm (H : Plane ≃ₜ Plane) (upper : Bool) (x : Plane) :
    dist ((halfChart H upper).symm (H x)) 0 = max |x.1| |(x.2-halfOffset upper)/(1/2 : ℝ)| := by
  rw [dist_eq_norm,sub_zero,halfChart,Homeomorph.symm_trans_apply,H.symm_apply_apply]
  change ‖(x.1,(x.2-halfOffset upper)/(1/2 : ℝ))‖ = _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]

/-- A point `H x` lies in the interior of the upper (lower) half chart exactly when `|x₁| < 1` and
    `0 < x₂ < 1` (respectively `-1 < x₂ < 0`). -/
theorem mem_halfChart_interior (H : Plane ≃ₜ Plane) (upper : Bool) (x : Plane) :
    H x ∈ interior (homeomorphicClosedDisk (halfChart H upper)) ↔
      |x.1| < 1 ∧ (if upper then 0 < x.2 ∧ x.2 < 1 else -1 < x.2 ∧ x.2 < 0) := by
  rw [homeomorphicClosedDisk_interior_eq,(halfChart H upper).image_eq_preimage_symm]
  change dist ((halfChart H upper).symm (H x)) 0 < 1 ↔ _
  rw [halfChart_norm,max_lt_iff]
  apply and_congr_right
  intro _
  rw [abs_lt]
  cases upper <;> simp only [halfOffset,Bool.false_eq_true, ite_false,ite_true] <;> constructor <;>
    rintro ⟨left,right⟩ <;> exact ⟨by linarith,by linarith⟩

/-- The wires of a half chart lie on the rim. -/
theorem halfChart_wire_on_rim (H : Plane ≃ₜ Plane) (upper : Bool) {x : ℝ} (bound : |x| ≤ 1) :
    H (x,0) ∈ frontier (homeomorphicClosedDisk (halfChart H upper)) := by
  rw [homeomorphicClosedDisk_frontier_eq,(halfChart H upper).image_eq_preimage_symm]
  change dist ((halfChart H upper).symm (H (x,0))) 0 = 1
  rw [halfChart_norm]
  have read : |((0,0) : Plane).2-halfOffset upper| / (1/2 : ℝ) = 1 := by
    cases upper <;> norm_num [halfOffset]
  change max |x| |(0-halfOffset upper)/(1/2 : ℝ)| = 1
  rw [abs_div,abs_of_pos (show (0 : ℝ) < 1/2 by norm_num),read,max_eq_right bound]

/-- The interiors of the two half charts are disjoint. -/
theorem halfInteriors_disjoint (H : Plane ≃ₜ Plane) :
    Disjoint (interior (homeomorphicClosedDisk (halfChart H false)))
      (interior (homeomorphicClosedDisk (halfChart H true))) := by
  rw [Set.disjoint_left]
  intro x left right
  let z := H.symm x
  have reads : H z = x := H.apply_symm_apply x
  have l := (mem_halfChart_interior H false z).mp (reads.symm ▸ left)
  have r := (mem_halfChart_interior H true z).mp (reads.symm ▸ right)
  exact (not_lt_of_ge r.2.1.le) l.2.2

end PlanarHom.MultiGraph.ArcSweepFinger
