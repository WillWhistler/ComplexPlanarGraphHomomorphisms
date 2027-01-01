module

public import SymPlGH.Problem.Body.BodyContourCapSchedule
public import SymPlGH.Problem.Body.BodyExteriorPaths
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.Body.BodyOriginalExteriorLeads

/-!
# Read a cut-and-close certificate on an actual selected forest ribbon

Every residual pair and retained lead keeps the exact original dart.
The forest disk and enclosing body use their supplied geometric
charts. The only order input is the measured row in the forest chart.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BodyContour

open Set unitInterval Kasteleyn PlaneDrawing CirclePoleChart RadialPottsAssemblyGeometry

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable [DecidableEq E] [DecidableEq B] {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- Coordinates of the old residual and retained exterior addresses. -/
abbrev originalPortPoints (outgoing : B → Dart E) : Dart E ⊕ B → Plane :=
  Sum.elim (originalDartCutPoint C) (originalDartCutPoint C ∘ outgoing)

end PlanarHom.MultiGraph.BodyContour
