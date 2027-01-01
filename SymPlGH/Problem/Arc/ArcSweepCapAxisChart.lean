module

public import SymPlGH.Problem.Arc.ArcChartEndpointAccess
public import SymPlGH.Problem.RedexDiskGluing

/-!
# Straighten the chosen access through both original cap rims

The centre arc is continued inward along one radius of each
cap. The opposite radii provide free endpoint access. The
resulting chart keeps the original route on its unit axis
and reads the inward continuations on both sides of it.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric unitInterval

private def inward (K : Plane ≃ₜ Plane) (p : Plane) : Path p (K 0) where
  toFun t := K ((1-(t : ℝ)) • K.symm p)
  continuous_toFun := K.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

private def beyond (K : Plane ≃ₜ Plane) (p : Plane) : C(I,Plane) :=
  ⟨fun t => K ((-(t : ℝ)/2) • K.symm p),K.continuous.comp (by fun_prop)⟩

end PlanarHom.MultiGraph.ArcSweepFinger
