module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly
public import SymPlGH.Problem.Fielded.FieldedIncidenceEquiv

/-!
# Count exactly the occupied vertices of a marked seam

Each sewn port pair becomes one private vertex. Every other
physical vertex keeps its address under the numbering equivalence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

/-- The number of vertices of an input. -/
def FieldedInput.vertexCount (input : FieldedInput P) : ℕ :=
  input.graph.val.leftVertices + input.graph.val.rightVertices

/-- An incidence equivalence preserves the vertex count. -/
theorem FieldedIncidenceEquiv.vertexCount {I J : FieldedInput P} (e : FieldedIncidenceEquiv I J) :
    J.vertexCount = I.vertexCount := by
  have count : Fintype.card (ShoreVertices I.graph.val) = Fintype.card (ShoreVertices J.graph.val) :=
    Fintype.card_congr e.incidence.vertex
  simpa only [FieldedInput.vertexCount,Fintype.card_sum,Fintype.card_fin] using count.symm

/-- An incidence equivalence preserves the edge count. -/
theorem FieldedIncidenceEquiv.edgeCount {I J : FieldedInput P} (e : FieldedIncidenceEquiv I J) :
    J.graph.val.edges.length = I.graph.val.edges.length := by
  have count : Fintype.card (Fin I.graph.val.edges.length) = Fintype.card (Fin J.graph.val.edges.length) :=
    Fintype.card_congr e.incidence.edge
  simpa only [Fintype.card_fin] using count.symm

namespace ResidueBoundaryGadget

variable {a b c : ℕ} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool} (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
