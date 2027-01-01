module

public import SymPlGH.Problem.Mixed.MixedTernaryDiskGeometry
public import SymPlGH.Problem.TernaryDiskCofacial
public import SymPlGH.Problem.Mixed.MixedCofacialFrame
public import SymPlGH.Problem.ClosedBoundaryPairValue
/-!
# A mixed two-port disk has a cofacial binary value

The two variables on the horizontal boundary become the
Boolean terminal names of the exact incidence network.
The ternary centres and the binary edges are kept separately.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical Matrix

variable {V E : Type} {n : ℕ}

/-- All points of the strict ordered drawing lie on or above
its exposed axis. -/
theorem OrderedBoundaryDrawing.support_upperHalfPlane {G : MultiGraph (Fin n ⊕ V) E}
    (D : OrderedBoundaryDrawing G) (p : Plane) (support : p ∈ D.drawing.support) : 0 ≤ p.2 := by
  have vertex (v : Fin n ⊕ V) : 0 ≤ (D.drawing.point v).2 := by
    rcases v with i | v
    · exact (D.boundaryAxis i).ge
    · exact (D.privateVertices v).le
  rcases support with ⟨v,rfl⟩ | onEdge
  · exact vertex v
  · simp only [Set.mem_iUnion,Set.mem_range] at onEdge
    obtain ⟨e,t,rfl⟩ := onEdge
    rcases eq_or_ne t 0 with rfl | start
    · rw [D.drawing.curve_zero]
      exact vertex _
    rcases eq_or_ne t 1 with rfl | finish
    · rw [D.drawing.curve_one]
      exact vertex _
    · exact (D.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints start finish)).le

namespace MixedTriangles

open PlanarHom.TwoTerminal

variable {C K : Type} [Fintype C] [Field K]

end MixedTriangles
end SymPlGH
