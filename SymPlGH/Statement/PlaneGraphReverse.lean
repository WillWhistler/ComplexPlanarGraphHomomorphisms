module

public import SymPlGH.Statement.PlanarCountingCore

/-!
# Reversing multigraph edge directions in a plane drawing

An edge occurrence has an orientation in the finite graph code. Reversing
that orientation changes neither the underlying embedding nor the value
of a symmetric graph-homomorphism interaction.
-/

@[expose] public section

namespace PlanarCounting.Statement

open unitInterval

/-- Reverse the endpoints of every edge occurrence. -/
def MultiGraph.reverse {V E : Type} (G : MultiGraph V E) :
    MultiGraph V E where
  src := G.dst
  dst := G.src

/-- A parameter is interior to the unit interval exactly when its reflection is. -/
theorem inside_symm_iff (t : I) :
    Inside (unitInterval.symm t) ↔ Inside t := by
  simp only [Inside, unitInterval.coe_symm_eq]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Follow each geometric edge curve in the opposite direction. -/
def PlaneDrawing.reverse {V E : Type} {G : MultiGraph V E}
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

/-- Reversing all edges of a plane multigraph gives a plane multigraph. -/
theorem MultiGraph.IsPlane.reverse {V E : Type}
    {G : MultiGraph V E} (hplane : G.IsPlane) :
    G.reverse.IsPlane := by
  obtain ⟨drawing⟩ := hplane
  exact ⟨drawing.reverse⟩

end PlanarCounting.Statement
