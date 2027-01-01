module

public import PlanarHom.RadialPottsAssemblyCircleCoordinates
public import PlanarHom.PlanarEmbedding
public import Mathlib.Tactic

/-!
# Scale and translate a plane drawing into a vertex ball

Positive affine scaling preserves every incidence and crossing exclusion.
The metric bound converts strict membership in the Euclidean unit disk to
strict membership in a ball for the product norm on `Plane`.
-/

@[expose] public section

noncomputable section
open Set unitInterval
namespace PlanarHom.MultiGraph

/-- Translate and scale plane coordinates. -/
def placeInBall (c : Plane) (r : ℝ) (p : Plane) : Plane :=
  (c.1 + r * p.1, c.2 + r * p.2)

theorem placeInBall_injective (c : Plane) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (placeInBall c r) := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  · dsimp [placeInBall] at hx
    have hm : r * p.1 = r * q.1 := by linarith
    exact mul_left_cancel₀ hr hm
  · dsimp [placeInBall] at hy
    have hm : r * p.2 = r * q.2 := by linarith
    exact mul_left_cancel₀ hr hm

theorem placeInBall_continuous (c : Plane) (r : ℝ) :
    Continuous (placeInBall c r) := by
  unfold placeInBall
  fun_prop

namespace PlaneDrawing
variable {V E : Type*} {G : MultiGraph V E}

/-- Place an existing drawing at a center and positive scale. -/
def placeInBall (D : PlaneDrawing G) (c : Plane) {r : ℝ} (hr : 0 < r) :
    PlaneDrawing G where
  point v := MultiGraph.placeInBall c r (D.point v)
  point_injective := (placeInBall_injective c hr.ne').comp D.point_injective
  curve e := ⟨fun t => MultiGraph.placeInBall c r (D.curve e t),
    (placeInBall_continuous c r).comp (D.curve e).continuous⟩
  curve_zero e := congrArg (MultiGraph.placeInBall c r) (D.curve_zero e)
  curve_one e := congrArg (MultiGraph.placeInBall c r) (D.curve_one e)
  interior_injective := by
    intro e f s t hs ht h
    exact D.interior_injective e f s t hs ht
      (placeInBall_injective c hr.ne' h)
  interior_avoids := by
    intro e t ht v h
    exact D.interior_avoids e t ht v
      (placeInBall_injective c hr.ne' h)

end PlaneDrawing

theorem dist_placeInBall_center (c p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    dist (placeInBall c r p) c = r * ‖p‖ := by
  rw [dist_eq_norm]
  have h : placeInBall c r p - c = r • p := by
    apply Prod.ext <;> simp [placeInBall, smul_eq_mul]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

theorem placeInBall_inside (c p : Plane) {r : ℝ} (hr : 0 < r)
    (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    dist (placeInBall c r p) c < r := by
  have hlen : PlanarHom.RadialPottsAssemblyGeometry.rayLength p < 1 := by
    have hnon := PlanarHom.RadialPottsAssemblyGeometry.rayLength_nonneg p
    have hsq := PlanarHom.RadialPottsAssemblyGeometry.rayLength_sq p
    nlinarith
  have hnorm := PlanarHom.RadialPottsAssemblyGeometry.norm_le_rayLength p
  rw [dist_placeInBall_center c p hr.le]
  nlinarith

end PlanarHom.MultiGraph
