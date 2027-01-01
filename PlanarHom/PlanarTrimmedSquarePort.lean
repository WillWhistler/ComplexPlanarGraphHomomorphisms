module

public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlaneDrawingAffineBall
public import PlanarHom.PlanarVertexPatchAssembly
public import Mathlib.Tactic

/-!
# Circle directions for actual product-norm trimming ports

Radial rescaling converts each named port on a host's product-norm sphere
to a unit Euclidean circle direction. Mapping that direction back through
the square disk and the host-ball placement recovers the exact original
port. The directions are distinct, including the two ports of a loop.
-/

@[expose] public section

noncomputable section
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.DiskSquareMap
open PlanarHom.Polygonal

namespace PlanarHom.MultiGraph.PlaneDrawing.Trimming
variable {V E : Type*} {G : MultiGraph V E}
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r) (v : V)

/-- Euclidean unit-circle direction of an actual trimming port. -/
def squarePortDirection (p : T.PortAt v) : Plane :=
  roundMap (r⁻¹ • (T.port p.val - d.point v))

theorem squarePortDirection_circle (hr0 : 0 < r) (p : T.PortAt v) :
    PlanarHom.RadialPottsAssemblyGeometry.rayLength (T.squarePortDirection v p) = 1 := by
  have hp : ‖T.port p.val - d.point v‖ = r := by
    have h := T.port_distance p.val
    rw [p.property, dist_eq_norm] at h
    exact h
  rw [squarePortDirection, rayLength_roundMap, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), hp]
  exact inv_mul_cancel₀ hr0.ne'

theorem squarePortDirection_position (hr0 : 0 < r) (p : T.PortAt v) :
    MultiGraph.placeInBall (d.point v) r (squareMap (T.squarePortDirection v p)) = T.port p.val := by
  rw [squarePortDirection, squareMap_roundMap]
  apply Prod.ext
  · change (d.point v).1 + r * (r⁻¹ * ((T.port p.val).1 - (d.point v).1)) =
        (T.port p.val).1
    field_simp [hr0.ne']
    ring
  · change (d.point v).2 + r * (r⁻¹ * ((T.port p.val).2 - (d.point v).2)) =
        (T.port p.val).2
    field_simp [hr0.ne']
    ring

theorem squarePortDirection_injective (hr0 : 0 < r) :
    Function.Injective (T.squarePortDirection v) := by
  intro p q h
  have hh := congrArg (fun z : Plane => MultiGraph.placeInBall (d.point v) r (squareMap z)) h
  rw [T.squarePortDirection_position v hr0 p,
    T.squarePortDirection_position v hr0 q] at hh
  exact Subtype.ext (T.port_injective hh)

theorem squarePortDirection_offset_ne_zero (hr0 : 0 < r) (p : T.PortAt v) :
    T.port p.val - d.point v ≠ 0 := by
  intro h
  have hd := T.port_distance p.val
  rw [p.property, dist_eq_norm, h, norm_zero] at hd
  linarith

/-- Radial normalization preserves the oriented order of any two port rays. -/
theorem squarePortDirection_cross_pos_iff (hr0 : 0 < r)
    (p q : T.PortAt v) :
    0 < cross (T.squarePortDirection v p) (T.squarePortDirection v q) ↔
      0 < cross (T.port p.val - d.point v) (T.port q.val - d.point v) := by
  let u := T.port p.val - d.point v
  let w := T.port q.val - d.point v
  have hu : u ≠ 0 := T.squarePortDirection_offset_ne_zero v hr0 p
  have hw : w ≠ 0 := T.squarePortDirection_offset_ne_zero v hr0 q
  have hscale : 0 < r⁻¹ := inv_pos.mpr hr0
  have hu' : r⁻¹ • u ≠ 0 := smul_ne_zero hscale.ne' hu
  have hw' : r⁻¹ • w ≠ 0 := smul_ne_zero hscale.ne' hw
  change 0 < cross (roundMap (r⁻¹ • u)) (roundMap (r⁻¹ • w)) ↔
    0 < cross u w
  rw [roundMap_cross_pos_iff hu' hw']
  simp only [cross_smul_left, cross_smul_right]
  have hc : 0 < r⁻¹ * r⁻¹ := mul_pos hscale hscale
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    (mul_pos_iff_of_pos_left hc : 0 < (r⁻¹ * r⁻¹) * cross u w ↔ 0 < cross u w)

end PlanarHom.MultiGraph.PlaneDrawing.Trimming
