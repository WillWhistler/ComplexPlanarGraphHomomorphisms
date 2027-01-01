module

public import PlanarHom.OccurrenceKasteleynClippedRegions
public import PlanarHom.OccurrenceKasteleynHostDiskRouting

/-!
# Turn between two exact sockets in a clipped disk

A clipped band ends on its own occurrence in a vertex circle.
The circle chart supplies an interior arc between any
two distinct band ends at that vertex, preserving both names.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping

open PlanarHom
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.RadialPottsAssemblyGeometry
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
variable {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {positive : Bool}
variable {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))

def cutAt (v : V) : HostFanChart F v :=
  Classical.choice (C.exists_hostFanChart v)

variable {v : V} (a b : HostDart G v)

abbrev diskTurnCurve :=
  C.hostDiskArc (C.cutAt v) ((C.cutAt v).height a 0) ((C.cutAt v).height b 0)

private theorem cutHeight_ne (apart : a ≠ b) :
    (C.cutAt v).height a 0 ≠ (C.cutAt v).height b 0 := by
  intro read
  have equality : (a,(0 : unitInterval)) = (b,(0 : unitInterval)) :=
    (C.cutAt v).injective read
  exact apart (congrArg Prod.fst equality)

/-- The two selected band endpoints are the exact endpoints of
the path through their shared vertex disk. -/
def diskTurnPath : Path (C.port a.val 0) (C.port b.val 0) where
  toContinuousMap := C.diskTurnCurve a b
  source' := by
    change C.diskTurnCurve a b 0 = _
    rw [diskTurnCurve,hostDiskArc_zero,hostCircleMap_port]
  target' := by
    change C.diskTurnCurve a b 1 = _
    rw [diskTurnCurve,hostDiskArc_one,hostCircleMap_port]

/-- The disk turn path between distinct points is injective. -/
theorem diskTurnPath_injective (apart : a ≠ b) :
    Function.Injective (C.diskTurnPath a b) :=
  C.hostDiskArc_injective (C.cutAt v) (C.cutHeight_ne a b apart)

/-- The disk turn path stays in the host disk. -/
theorem diskTurnPath_mem_disk (apart : a ≠ b) (t : unitInterval) :
    C.diskTurnPath a b t ∈ C.hostDisk v :=
  C.hostDiskArc_radius_le (C.cutAt v) (C.cutHeight_ne a b apart) t

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
