module

public import PlanarHom.GraphCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents

/-!
# Source multigraph codes as checked local graph codes

The source graph code stores an explicit vertex count and an ordered list of
edge endpoint pairs. A validity proof turns its endpoints into finite indices.
The resulting local code keeps the same vertices and edge occurrences.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open PlanarHom.Complexity

/-- The edge list of a valid source graph code, with checked endpoint indices. -/
def sourceEdges (g : GraphCode) (valid : g.Valid) :
    List (Fin g.vertices × Fin g.vertices) :=
  List.ofFn fun edge : Fin g.edges.length =>
    (⟨(g.edges.get edge).1, (valid _ (List.get_mem _ _)).1⟩,
     ⟨(g.edges.get edge).2, (valid _ (List.get_mem _ _)).2⟩)

/-- A valid graph code has as many source edges as edges. -/
@[simp] theorem sourceEdges_length (g : GraphCode) (valid : g.Valid) :
    (sourceEdges g valid).length = g.edges.length := by
  simp [sourceEdges]

/-- Exact local graph query for a valid source multigraph word. -/
def GraphCode.toLocalCode (g : GraphCode) (valid : g.Valid) : Code :=
  ofEdges g.vertices (sourceEdges g valid)

/-- A valid source graph code and its local graph code have the same graph-homomorphism value. -/
theorem GraphCode.toLocalCode_value {R : Type} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (g : GraphCode) (valid : g.Valid) :
    value M (toLocalCode g valid) =
      PlanarHom.Complexity.GraphCode.evaluate g valid M (fun _ => 1) := by
  rw [toLocalCode, value_ofEdges_eq_list]
  unfold PlanarHom.Complexity.GraphCode.evaluate
    PlanarHom.MultiGraph.partition PlanarHom.MultiGraph.assignmentWeight
  simp only [Finset.prod_const_one, one_mul]
  apply Finset.sum_congr (by ext x; simp)
  intro assignment _
  rw [← Fin.prod_ofFn]
  simp [edgeWeight, sourceEdges, List.map_ofFn,
    PlanarHom.Complexity.GraphCode.toMultiGraph]
  congr 1

end SymPlGH.Problem.GraphMatrix
