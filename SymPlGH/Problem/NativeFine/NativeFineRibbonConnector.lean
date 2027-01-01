module

public import SymPlGH.Problem.NativeSeam.NativeSeamDiskAssembly
public import SymPlGH.Problem.Original.OriginalRibbonFineLanes

/-!
# Use the original fine strands as the native roster's connectors

The local pieces occupy their actual supports. Open connectors
avoid those supports because any intersection is a named endpoint.
The native incidence graph contracts exactly these original rails.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

variable {l r : ℕ} {P : Presentation l r} {C : Type} {Port : C → Type}
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {regions : V → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E → Set Plane} (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a))
  (apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip)
  (width : E → ℕ)
  (A : NativeSeamGraph P Port (Σ e, Fin (width e)))
  (ends : ((c : C) × Port c) ≃ (Σ e, Fin (width e)) × Bool)
  (piece : ∀ c, PlaneDrawing (A.localGraph c))

private abbrev outside := fineRibbonDrawing strip apart width

end SymPlGH.TwoSorted.NativeSeamGraph
