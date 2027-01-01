module

public import PlanarHom.PlanarEmbedding

/-!
# Reversal of a plane multigraph drawing

Each edge curve is traversed in the opposite direction. The embedding
and planarity are preserved, including loops and parallel edges.
-/

@[expose] public section

noncomputable section
open unitInterval
namespace PlanarHom.MultiGraph

theorem inside_symm_iff (t : I) : Inside (unitInterval.symm t) ↔ Inside t := by
  simp only [Inside, unitInterval.coe_symm_eq]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

def PlaneDrawing.reverse {V E : Type*} {G : MultiGraph V E}
    (drawing : PlaneDrawing G) : PlaneDrawing G.reverse where
  point := drawing.point
  point_injective := drawing.point_injective
  curve edge := ⟨fun t => drawing.curve edge (unitInterval.symm t),
    (drawing.curve edge).continuous.comp unitInterval.continuous_symm⟩
  curve_zero edge := by
    simpa [MultiGraph.reverse] using drawing.curve_one edge
  curve_one edge := by
    simpa [MultiGraph.reverse] using drawing.curve_zero edge
  interior_injective edge other s t hs ht hcurve := by
    obtain ⟨hedge, hparameter⟩ := drawing.interior_injective
      edge other (unitInterval.symm s) (unitInterval.symm t)
      ((inside_symm_iff s).2 hs) ((inside_symm_iff t).2 ht) hcurve
    exact ⟨hedge, unitInterval.symm_bijective.injective hparameter⟩
  interior_avoids edge t ht vertex :=
    drawing.interior_avoids edge (unitInterval.symm t)
      ((inside_symm_iff t).2 ht) vertex

theorem Planar.reverse {V E : Type*}
    {G : MultiGraph V E} (hplane : G.Planar) :
    G.reverse.Planar := by
  obtain ⟨drawing⟩ := hplane
  exact ⟨drawing.reverse⟩

end PlanarHom.MultiGraph
