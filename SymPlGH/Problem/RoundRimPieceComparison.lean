module

public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import Mathlib.Topology.Separation.Hausdorff
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport

/-!
# Match the pieces of two subdivided round rims

The two traversals have the same ordered labels. On each piece one
can prescribe an arbitrary endpoint-preserving interval homeomorphism.
The resulting rim homeomorphism maps each named piece onto its counterpart.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

namespace PlaneDrawing

variable {V E : Type*} {G : MultiGraph V E}

end PlaneDrawing

/-- A closed rim subdivided at (n) strictly ordered interior times.
Its incidence depends only on the number of pieces. -/
def roundRimCutDrawing (H : Plane ≃ₜ Plane) (base : Circle) {n : ℕ}
    (time : Fin n → I) (ordered : StrictMono time) (inside : ∀ i, Inside (time i)) :
    PlaneDrawing ((OrderedEdgeCuts.ofSortedTimes (fun _ : Unit => n) (fun _ => time)
      (fun _ => ordered) (fun _ => inside)).graph rimLoopGraph) :=
  (OrderedEdgeCuts.ofSortedTimes (fun _ => n) (fun _ => time) (fun _ => ordered)
    (fun _ => inside)).drawing
    (rimLoopDrawing (roundRimTraversal H base) (by simp) (roundRimTraversal_simple H base)
      (fun _ => roundRimTraversal_off_base H base))

end PlanarHom.MultiGraph
