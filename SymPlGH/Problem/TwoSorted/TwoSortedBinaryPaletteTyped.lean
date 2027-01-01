module

public import SymPlGH.Problem.TwoSorted.TwoSortedBinaryPalettePlane
public import SymPlGH.Problem.TwoSorted.TwoSortedBlockValue
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetCode

/-!
# Typed edge lists as fixed two-signature binary queries

The public graph code erases Boolean labels, while the CSP occurrence
list retains each label in the same edge position. The exact value
identity below only requires incidence at every declared vertex.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical BigOperators

variable {l r n m : ℕ}

/-- The source Boolean mark at the same index as its graph edge. -/
def typedEdgeLabels (edges : List ((Fin n × Fin m) × Bool)) :
    Fin (graphCodeOfTypedLabelledEdges edges).edges.length → Bool :=
  fun i => (edges.get (Fin.cast (by
    simp [graphCodeOfTypedLabelledEdges]) i)).2

/-- A plane drawing of the erased edge list supplies the public CSP
query promise; the edge labels remain in the constraint occurrences. -/
def typedEdgesPlaneInput
    (edges : List ((Fin n × Fin m) × Bool))
    (hplane : ((graphCodeOfTypedLabelledEdges edges).toGraph
      (graphCodeOfTypedLabelledEdges_valid edges)).IsPlane) : PlaneInput :=
  ⟨graphCodeOfTypedLabelledEdges edges,
    ⟨graphCodeOfTypedLabelledEdges_valid edges, hplane⟩⟩

end SymPlGH.TwoSorted
