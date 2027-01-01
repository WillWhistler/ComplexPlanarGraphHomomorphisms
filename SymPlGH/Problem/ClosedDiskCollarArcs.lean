module

public import SymPlGH.Problem.ClosedDiskFamilies
public import Mathlib.Topology.UnitInterval

/-!
# Keep boundary ports in a positive collar

Radial segments in the ambient chart carry literal boundary ports
out to a larger shell. Every segment meets the old fill only at its
source, and distinct ports have disjoint segments.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable (H : Plane ≃ₜ Plane) {r : ℝ}

abbrev ClosedDiskCollarArcs.radius (r : ℝ) (t : I) : ℝ := 1 + (r-1)*(t:ℝ)
open ClosedDiskCollarArcs

/-- A collar segment starts at the supplied boundary point and runs
outward in its chart, without changing its port label. -/
def homeomorphicDiskCollarArc (r : ℝ) (p : Plane) : C(I,Plane) :=
  ⟨fun t => H (radius r t • H.symm p),by dsimp only [radius]; fun_prop⟩

/-- The collar arc at time zero is its starting point. -/
@[simp] theorem homeomorphicDiskCollarArc_zero (p : Plane) :
    homeomorphicDiskCollarArc H r p 0 = p := by
  change H ((1+(r-1)*(0:ℝ)) • H.symm p) = p
  simp

private theorem radius_lower (large : 1 < r) (t : I) : 1 ≤ radius r t :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr large.le) t.property.1)

private theorem shell_norm {p : Plane} (onBoundary : p ∈ H '' Metric.sphere (0 : Plane) 1) :
    ‖H.symm p‖ = 1 := by
  obtain ⟨x,h,rfl⟩ := onBoundary
  simpa only [H.symm_apply_apply,Metric.mem_sphere,dist_zero_right] using h

/-- The collar arc has the prescribed radius in the disk chart. -/
theorem homeomorphicDiskCollarArc_norm (large : 1 < r) {p : Plane}
    (onBoundary : p ∈ H '' Metric.sphere (0 : Plane) 1) (t : I) :
    ‖H.symm (homeomorphicDiskCollarArc H r p t)‖ = radius r t := by
  change ‖H.symm (H (radius r t • H.symm p))‖ = radius r t
  rw [H.symm_apply_apply,norm_smul,Real.norm_of_nonneg (zero_le_one.trans (radius_lower large t)),
    shell_norm H onBoundary,mul_one]

/-- Every point after the initial port avoids the original filled disc. -/
theorem homeomorphicDiskCollarArc_off_inner (large : 1 < r) {p : Plane}
    (onBoundary : p ∈ H '' Metric.sphere (0 : Plane) 1) {t : I} (later : 0 < (t:ℝ)) :
    homeomorphicDiskCollarArc H r p t ∉ homeomorphicClosedDisk H := by
  rintro ⟨x,mem,equal⟩
  have read := homeomorphicDiskCollarArc_norm H large onBoundary t
  rw [← equal,H.symm_apply_apply] at read
  rw [Metric.mem_closedBall,dist_zero_right,read] at mem
  have positive : 0 < (r-1)*(t:ℝ) := mul_pos (sub_pos.mpr large) later
  change 1+(r-1)*(t:ℝ) ≤ 1 at mem
  linarith

/-- Collar arcs keep the separate physical port names and parameters. -/
theorem homeomorphicDiskCollarArc_injective (large : 1 < r) {p q : Plane}
    (first : p ∈ H '' Metric.sphere (0 : Plane) 1)
    (second : q ∈ H '' Metric.sphere (0 : Plane) 1) {s t : I}
    (equal : homeomorphicDiskCollarArc H r p s = homeomorphicDiskCollarArc H r q t) :
    p = q ∧ s = t := by
  have radii : radius r s = radius r t :=
    (homeomorphicDiskCollarArc_norm H large first s).symm.trans
      ((congrArg (fun p => ‖H.symm p‖) equal).trans (homeomorphicDiskCollarArc_norm H large second t))
  have sameTime : s = t := by
    apply Subtype.ext
    have product : (r-1)*(s:ℝ) = (r-1)*(t:ℝ) := add_left_cancel radii
    exact mul_left_cancel₀ (sub_pos.mpr large).ne' product
  subst t
  refine ⟨H.symm.injective ?_,rfl⟩
  have read : radius r s • H.symm p = radius r s • H.symm q := H.injective equal
  have nz : radius r s ≠ 0 := ne_of_gt (zero_lt_one.trans_le (radius_lower large s))
  have scaled := congrArg (fun x : Plane => (radius r s)⁻¹ • x) read
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using scaled

end PlanarHom.MultiGraph
