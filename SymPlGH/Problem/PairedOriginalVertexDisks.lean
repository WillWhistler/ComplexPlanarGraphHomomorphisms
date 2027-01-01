module

public import SymPlGH.Problem.VertexDiskCurveContacts
public import SymPlGH.Problem.RadialPlaneHomeomorph

/-!
# Carry the entire vertex star with its matched rim

A comparison of the unit rim coordinates extends radially, keeping
each normalized original path parameter. At the rim it is exactly
the supplied comparison, including any prescribed cap intervals.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingVertexDisk

open Kasteleyn Set unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} {D₀ D₁ : PlaneDrawing G}
variable {v : V} {U₀ U₁ : Set Plane}
variable (C₀ : ExactDrawingVertexDisk D₀ v U₀) (C₁ : ExactDrawingVertexDisk D₁ v U₁)

/-- Compare the physical vertex charts using a specified normalized rim map. -/
def compare (u : UnitRay ≃ₜ UnitRay) : Plane ≃ₜ Plane :=
  ((((C₀.coordinates.trans (Homeomorph.smulOfNeZero C₀.radius⁻¹
    (inv_ne_zero C₀.radius_pos.ne'))).trans (radialHomeomorph u)).trans
    (Homeomorph.smulOfNeZero C₁.radius C₁.radius_pos.ne')).trans C₁.coordinates.symm)

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingVertexDisk
