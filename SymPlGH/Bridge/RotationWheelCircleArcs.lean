module

public import SymPlGH.Bridge.RotationWheelRimPaths
public import SymPlGH.Source.CircleRimPaths

/-!
# Read a drawn wheel rim in the centre's circle chart

Each original rim occurrence gives an exterior return path at
its two measured spoke heights. This identifies cyclic order
from an actual clipped drawing of the wheel graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart SymPlGH.Source
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] (R : RotationRows G)
variable {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))
    {v : V} (H : HostFanChart F (.inr v))

/-- Local degree ports of the original graph name the actual
outgoing spokes in the decorated vertex disk. -/
def centrePort (a : HostDart G v) : HostDart (graph R) (.inr v) :=
  ⟨spokeCenter a.val,congrArg Sum.inr a.property⟩

/-- The next host dart at the centre in the rotation. -/
def nextCentrePort (a : HostDart G v) : HostDart G v :=
  ⟨R.rotation a.val,(R.rotation_host a.val).trans a.property⟩

/-- The height of the centre port of a host dart. -/
def measuredHeight (a : HostDart G v) : ℝ := H.height (centrePort R a) 0

def normalize_rotationWheelCircleArcs (p : Plane) : Plane := rotate H.pole (p-d.drawing.point (.inr v))

theorem normalize_continuous : Continuous (normalize_rotationWheelCircleArcs R H) := by
  unfold normalize_rotationWheelCircleArcs rotate
  fun_prop

private theorem normalize_injective : Function.Injective (normalize_rotationWheelCircleArcs R H) := by
  intro p q read
  exact sub_left_inj.mp (rotate_injective H.pole_circle read)

theorem normalize_rayLength (p : Plane) :
    rayLength (normalize_rotationWheelCircleArcs R H p) = rayLength (p-d.drawing.point (.inr v)) := by
  let delta := p-d.drawing.point (.inr v)
  change rayLength (rotate H.pole delta) = rayLength delta
  rw [← unrotate_rayLength H.pole_circle (rotate H.pole delta),unrotate_rotate H.pole_circle]

theorem normalize_port (a : HostDart G v) :
    normalize_rotationWheelCircleArcs R H (C.port (spokeCenter a.val) 0) = C.radius • diskMap (0,measuredHeight R H a) := by
  have read := C.hostCircleMap_port H (centrePort R a) 0
  change _ = C.port (spokeCenter a.val) 0 at read
  rw [← read]
  unfold normalize_rotationWheelCircleArcs
  change rotate H.pole (d.drawing.point (.inr v) +
    C.radius • unrotate H.pole (diskMap (0,measuredHeight R H a))-d.drawing.point (.inr v)) = _
  rw [add_sub_cancel_left]
  have linear (k : ℝ) (p : Plane) : rotate H.pole (k • p) = k • rotate H.pole p := by
    apply Prod.ext <;> simp [rotate,smul_eq_mul] <;> ring
  rw [linear,rotate_unrotate H.pole_circle]

/-- An exact rim arc in the normalized circle chart. -/
def exteriorRimArc (a : HostDart G v) :
    OutsideCircleArc (0 : Plane) C.radius (measuredHeight R H a)
      (measuredHeight R H (nextCentrePort R a)) where
  path := ⟨fun t => normalize_rotationWheelCircleArcs R H (rimPath R C a.val t),
    (normalize_continuous R H).comp (rimPath R C a.val).continuous⟩
  start := by
    change normalize_rotationWheelCircleArcs R H (rimPath R C a.val 0) = _
    rw [Path.source,normalize_port,zero_add]
  finish := by
    change normalize_rotationWheelCircleArcs R H (rimPath R C a.val 1) = _
    rw [Path.target,zero_add]
    exact normalize_port R C H (nextCentrePort R a)
  outside t active := by
    change C.radius < rayLength (normalize_rotationWheelCircleArcs R H (rimPath R C a.val t)-0)
    have centerRead := congrArg (fun site : V => d.drawing.point (.inr site)) a.property
    rw [sub_zero,normalize_rayLength,← centerRead]
    exact rimPath_exterior R C a.val t active

/-- Normalization preserves physical separation of disjoint rim steps. -/
theorem exteriorRimArcs_distinct (a b : HostDart G v)
    (different : a.val ≠ b.val) (across : a.val ≠ R.rotation b.val) (along : R.rotation a.val ≠ b.val)
    (s t : unitInterval) : (exteriorRimArc R C H a).path s ≠ (exteriorRimArc R C H b).path t := by
  intro contact
  have eq := normalize_injective R H contact
  exact Set.disjoint_left.mp (rimPaths_disjoint R C different across along) ⟨s,rfl⟩ ⟨t,eq.symm⟩

end SymPlGH.Bridge.RotationWheel
