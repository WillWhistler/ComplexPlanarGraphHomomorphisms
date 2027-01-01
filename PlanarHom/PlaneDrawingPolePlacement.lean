module

public import PlanarHom.OccurrenceKasteleynCircleCorners
public import PlanarHom.PlaneDrawingAffineBall
public import Mathlib.Tactic

/-!
# Placing a disk drawing at a chosen circle pole

The copied circle chart already supplies inverse rotation and its radius
law. This module applies that inverse to an entire ordinary drawing, then
scales and translates it into a vertex ball. The explicit port equation
identifies a Cayley height with its original circle direction.
-/

@[expose] public section

noncomputable section
open Set unitInterval

namespace PlanarHom.CirclePoleChart
open MultiGraph RadialPottsAssemblyGeometry

theorem unrotate_continuous (p : Plane) : Continuous (unrotate p) := by
  unfold unrotate
  fun_prop

theorem unrotate_norm_sq {p : Plane} (hp : rayLength p = 1) (q : Plane) :
    (unrotate p q).1 ^ 2 + (unrotate p q).2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  have hs := rayLength_sq (unrotate p q)
  rw [unrotate_rayLength hp, rayLength_sq] at hs
  exact hs.symm

theorem unrotate_height_realizes {p q : Plane}
    (hp : rayLength p = 1) (hq : rayLength q = 1) (hne : q ≠ p) :
    unrotate p (diskMap (0, height p q)) = q := by
  rw [height_realizes hp hq hne]
  exact unrotate_rotate hp q

theorem placed_disk_inside (c p q : Plane) {r : ℝ}
    (hr : 0 < r) (hp : rayLength p = 1)
    (hq : q.1 ^ 2 + q.2 ^ 2 < 1) :
    dist (MultiGraph.placeInBall c r (unrotate p q)) c < r := by
  apply MultiGraph.placeInBall_inside c _ hr
  rw [unrotate_norm_sq hp]
  exact hq

end PlanarHom.CirclePoleChart

namespace PlanarHom.MultiGraph.PlaneDrawing
open CirclePoleChart RadialPottsAssemblyGeometry
variable {V E : Type*} {G : MultiGraph V E}

/-- Undo the chosen pole rotation throughout a literal plane drawing. -/
def unrotate (D : PlaneDrawing G) (p : Plane) (hp : rayLength p = 1) :
    PlaneDrawing G where
  point v := CirclePoleChart.unrotate p (D.point v)
  point_injective := (unrotate_injective hp).comp D.point_injective
  curve e := ⟨fun t => CirclePoleChart.unrotate p (D.curve e t),
    (unrotate_continuous p).comp (D.curve e).continuous⟩
  curve_zero e := congrArg (CirclePoleChart.unrotate p) (D.curve_zero e)
  curve_one e := congrArg (CirclePoleChart.unrotate p) (D.curve_one e)
  interior_injective := by
    intro e f s t hs ht h
    exact D.interior_injective e f s t hs ht (unrotate_injective hp h)
  interior_avoids := by
    intro e t ht v h
    exact D.interior_avoids e t ht v (unrotate_injective hp h)

/-- Return the normalized disk drawing to the host orientation and place it
in a specified positive-radius vertex ball. -/
def placePoleDisk (D : PlaneDrawing G) (p : Plane) (hp : rayLength p = 1)
    (c : Plane) {r : ℝ} (hr : 0 < r) : PlaneDrawing G :=
  (D.unrotate p hp).placeInBall c hr

end PlanarHom.MultiGraph.PlaneDrawing
