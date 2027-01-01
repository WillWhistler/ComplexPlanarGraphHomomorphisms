module

public import PlanarHom.FisherTrimmedCurves
public import PlanarHom.PlanarRadialTails

/-!
# The trimmed host port skeleton

Cut every occurrence near its endpoints, retaining its middle as an edge
between its two named ports. The original drawing gives an actual plane
drawing of this skeleton with the exact port positions chosen by trimming.
-/

@[expose] public section

noncomputable section
open Set unitInterval
namespace PlanarHom.MultiGraph

variable {V E : Type*}

/-- One retained middle arc for each original edge occurrence. -/
def portSkeletonGraph (E : Type*) : MultiGraph (E × Bool) E where
  src e := (e, false)
  dst e := (e, true)

namespace PlaneDrawing.Trimming

variable {G : MultiGraph V E} {d : PlaneDrawing G} {r : ℝ}
variable (T : d.Trimming r)

/-- The middle arcs and their distinct trimmed endpoints form a literal
ordinary plane drawing. Its point map is exactly `T.port`. -/
def portSkeletonDrawing (hr0 : 0 < r)
    (hr : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v)) :
    PlaneDrawing (portSkeletonGraph E) where
  point := T.port
  point_injective := T.port_injective
  curve := T.trimmedCurve
  curve_zero := T.trimmedCurve_zero
  curve_one := T.trimmedCurve_one
  interior_injective := by
    intro e f s t _ _ heq
    exact T.trimmedCurve_interior_injective e f s t heq
  interior_avoids := by
    intro e t ht p heq
    have hout := T.trimmedCurve_outside hr0 hr e t ht (T.portVertex p)
    rw [heq, T.port_distance p] at hout
    exact (lt_irrefl r hout)

theorem portSkeleton_planar (T : d.Trimming r) (hr0 : 0 < r)
    (hr : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v)) :
    (portSkeletonGraph E).Planar := ⟨T.portSkeletonDrawing hr0 hr⟩

end PlaneDrawing.Trimming
end PlanarHom.MultiGraph
