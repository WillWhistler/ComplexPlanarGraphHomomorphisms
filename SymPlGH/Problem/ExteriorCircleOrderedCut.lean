module

public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import PlanarHom.PlaneDrawingCircleCutToHalfPlane
public import PlanarHom.OccurrenceKasteleynHostFanChart

/-!
# Expose an exterior circle cut in the opposite rooted order

A pole in an omitted gap sends the exterior of the circle into
the upper half-plane. Reflected horizontal coordinates place the
specified circle ports in reverse order while retaining every
vertex and edge occurrence of the drawing.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.PlanarityCircleCrossing

namespace ExteriorCircleCut

variable {V E : Type} {G : MultiGraph V E} {n : ℕ}
variable (d : PlaneDrawing G) (pole : Plane) (poleCircle : rayLength pole = 1)

def ExteriorCircleOrderedCut.coordinate (pole p : Plane) : Plane :=
  let image := outsideTransform (CirclePoleChart.rotate pole p)
  (-image.1,image.2)
open ExteriorCircleOrderedCut

include poleCircle in
theorem coordinate_injective {p q : Plane} (hp : p ≠ pole) (hq : q ≠ pole)
    (same : coordinate pole p = coordinate pole q) : p = q := by
  apply CirclePoleChart.rotate_injective poleCircle
  apply outsideTransform_injective (CirclePoleChart.rotate_ne_pole poleCircle hp)
    (CirclePoleChart.rotate_ne_pole poleCircle hq)
  obtain ⟨horizontal,vertical⟩ := Prod.mk.inj same
  exact Prod.ext (neg_injective horizontal) vertical

include poleCircle in
theorem coordinate_nonneg {p : Plane} (hp : p ≠ pole) (outside : 1 ≤ p.1^2+p.2^2) :
    0 ≤ (coordinate pole p).2 := by
  apply outsideTransform_upper (CirclePoleChart.rotate_ne_pole poleCircle hp)
  rwa [CirclePoleChart.rotate_norm_sq,CirclePoleChart.unit_sq poleCircle,one_mul]

include poleCircle in
theorem coordinate_pos {p : Plane} (hp : p ≠ pole) (outside : 1 < p.1^2+p.2^2) :
    0 < (coordinate pole p).2 := by
  change 0 < -((1 - _ - _) / inverseDen (CirclePoleChart.rotate pole p))
  apply neg_pos.mpr
  refine div_neg_of_neg_of_pos ?_ (inverseDen_pos (CirclePoleChart.rotate_ne_pole poleCircle hp))
  have radius := CirclePoleChart.rotate_norm_sq pole p
  rw [CirclePoleChart.unit_sq poleCircle,one_mul] at radius
  linarith

include poleCircle in
theorem coordinate_at_port {p : Plane} (onCircle : rayLength p = 1) (hp : p ≠ pole) :
    coordinate pole p = (-CirclePoleChart.height pole p,0) := by
  first | rw [coordinate, ← CirclePoleChart.height_realizes poleCircle onCircle hp, outsideTransform_boundary] | (rw [coordinate]; dsimp only; rw [← CirclePoleChart.height_realizes poleCircle onCircle hp, outsideTransform_boundary])

variable (pointOutside : ∀ v, 1 ≤ (d.point v).1^2 + (d.point v).2^2)
variable (curveOutside : ∀ e t, Inside t → 1 < (d.curve e t).1^2 + (d.curve e t).2^2)
variable (pointAvoid : ∀ v, d.point v ≠ pole)

include poleCircle curveOutside pointAvoid in
theorem curve_avoid (e : E) (t : I) : d.curve e t ≠ pole := by
  by_cases zero : t = 0
  · rw [zero,d.curve_zero]
    exact pointAvoid _
  by_cases one : t = 1
  · rw [one,d.curve_one]
    exact pointAvoid _
  intro hit
  have away := curveOutside e t (PlaneDrawing.inside_of_ne_endpoints zero one)
  rw [hit,CirclePoleChart.unit_sq poleCircle] at away
  exact (lt_irrefl _ away).elim

def transportedCurve (e : E) : C(I,Plane) := by
  let rotated : C(I,Plane) := ⟨fun t => CirclePoleChart.rotate pole (d.curve e t),
    by unfold CirclePoleChart.rotate; fun_prop⟩
  let exterior := outsidePath rotated (fun t => CirclePoleChart.rotate_ne_pole poleCircle
    (curve_avoid d pole poleCircle curveOutside pointAvoid e t))
  exact ⟨fun t => (-(exterior t).1,(exterior t).2), by fun_prop⟩

theorem transportedCurve_apply (e : E) (t : I) :
    transportedCurve d pole poleCircle curveOutside pointAvoid e t = coordinate pole (d.curve e t) := rfl

/-- Transport the entire exterior graph using the same pole-gap
chart at every point. -/
def drawing : PlaneDrawing G where
  point v := coordinate pole (d.point v)
  point_injective := by
    intro v w same
    exact d.point_injective (coordinate_injective pole poleCircle (pointAvoid v) (pointAvoid w) same)
  curve := transportedCurve d pole poleCircle curveOutside pointAvoid
  curve_zero e := by rw [transportedCurve_apply,d.curve_zero]
  curve_one e := by rw [transportedCurve_apply,d.curve_one]
  interior_injective := by
    intro e f s t hs ht same
    rw [transportedCurve_apply,transportedCurve_apply] at same
    exact d.interior_injective e f s t hs ht (coordinate_injective pole poleCircle
      (curve_avoid d pole poleCircle curveOutside pointAvoid e s)
      (curve_avoid d pole poleCircle curveOutside pointAvoid f t) same)
  interior_avoids := by
    intro e t ht v same
    rw [transportedCurve_apply] at same
    exact d.interior_avoids e t ht v (coordinate_injective pole poleCircle
      (curve_avoid d pole poleCircle curveOutside pointAvoid e t) (pointAvoid v) same)

/-- At an actual circle cut, exact increasing chart heights certify
the reverse order for all native boundary addresses. -/
def orderedReverse (ports : Fin n ↪ V)
    (onCircle : ∀ i, rayLength (d.point (ports i)) = 1)
    (order : StrictMono (fun i => CirclePoleChart.height pole (d.point (ports i)))) :
    OrderedPortDrawing G (Fin.revPerm.toEmbedding.trans ports) where
  drawing := drawing d pole poleCircle curveOutside pointAvoid
  nonnegative v := coordinate_nonneg pole poleCircle (pointAvoid v) (pointOutside v)
  curves e t inside := by
    change 0 < (transportedCurve d pole poleCircle curveOutside pointAvoid e t).2
    rw [transportedCurve_apply]
    exact coordinate_pos pole poleCircle (curve_avoid d pole poleCircle curveOutside pointAvoid e t)
      (curveOutside e t inside)
  axis i := congrArg Prod.snd (coordinate_at_port pole poleCircle (onCircle i.rev) (pointAvoid (ports i.rev)))
  order := by
    intro i j earlier
    change (coordinate pole (d.point (ports i.rev))).1 < (coordinate pole (d.point (ports j.rev))).1
    rw [coordinate_at_port pole poleCircle (onCircle i.rev) (pointAvoid (ports i.rev)),
      coordinate_at_port pole poleCircle (onCircle j.rev) (pointAvoid (ports j.rev))]
    exact neg_lt_neg (order (Fin.rev_lt_rev.mpr earlier))

end ExteriorCircleCut

end SymPlGH

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.HostFanChart

open Kasteleyn

variable {V E : Type*} [Fintype V] [Fintype E] {G : MultiGraph V E}
  {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {positive : Bool}
  {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)} {v : V}

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.HostFanChart
