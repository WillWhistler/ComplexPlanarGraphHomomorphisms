module

public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder

/-!
# Route every fine port between two ordered circles

Each labelled lane uses the same positive radial parameter.
At each radial level the circle clock is a convex combination
of the two ordered boundary clocks. Distinct labels therefore
stay disjoint even when the two port positions differ.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval PlaneDrawing RadialPottsAssemblyGeometry

private def circleRay (base : Circle) (t : I) : Plane :=
  Complex.equivRealProdCLM ((base * Circle.exp (2 * Real.pi * (t : ℝ)) : Circle) : ℂ)

end PlanarHom.MultiGraph
