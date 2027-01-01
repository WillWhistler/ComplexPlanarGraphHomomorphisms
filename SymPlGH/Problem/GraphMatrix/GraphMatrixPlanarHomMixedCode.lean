module

public import PlanarHom.MixedEvaluationSemantics
public import PlanarHom.CodecSizeBounds
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomGraphCode

/-!
# The one-matrix promised source as a checked local graph query

The source's ordinary theorem uses a mixed-language code. With one binary
label and no unary labels, validity forces each occurrence to be an edge of
the sole matrix. The explicit vertex count is preserved.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open PlanarHom.Complexity

private theorem univ_eq_across_fintypes {α : Type*}
    (left right : Fintype α) :
    @Finset.univ α left = @Finset.univ α right := by
  apply Finset.ext
  intro x
  constructor
  · intro _
    exact @Finset.mem_univ α right x
  · intro _
    exact @Finset.mem_univ α left x

/-- Erase the unique binary label from a source mixed-language word. -/
abbrev MixedCode.toGraphCode (g : MixedCode) : GraphCode where
  vertices := g.vertices
  edges := g.edges.map fun edge => (edge.1, edge.2.1)

/-- The graph code of a mixed code is valid. -/
theorem MixedCode.toGraphCode_valid (g : MixedCode)
    (valid : g.Valid 1 0) : (toGraphCode g).Valid := by
  intro edge hedge
  obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hedge
  exact ⟨(valid.1 source hsource).1, (valid.1 source hsource).2.1⟩

/-- A mixed code valid with no unary types has no unary constraints. -/
theorem MixedCode.unaries_nil (g : MixedCode)
    (valid : g.Valid 1 0) : g.unaries = [] := by
  cases h : g.unaries with
  | nil => rfl
  | cons unary rest =>
      have hmem : unary ∈ g.unaries := by simp [h]
      have himpossible := (valid.2 unary hmem).2
      omega

/-- A promised one-matrix source value agrees with the graph-code value,
with the same isolated vertices and ordered edge multiplicities. -/
theorem MixedCode.evaluate_one_binary_eq_graphCode
    {R : Type} [CommSemiring R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R)
    (g : MixedCode) (valid : g.Valid 1 0) :
    g.evaluate valid (fun _ => M) (fun i : Fin 0 => i.elim0) (fun _ => 1) =
      (toGraphCode g).evaluate (toGraphCode_valid g valid) M (fun _ => 1) := by
  unfold PlanarHom.Complexity.MixedCode.evaluate
    PlanarHom.Complexity.GraphCode.evaluate
    PlanarHom.MultiGraph.partition PlanarHom.MultiGraph.assignmentWeight
  rw [unaries_nil g valid]
  simp only [List.map_nil, List.prod_nil, mul_one, Finset.prod_const_one, one_mul]
  apply Finset.sum_congr (univ_eq_across_fintypes _ _)
  intro assignment _
  rw [← Fin.prod_ofFn]
  rw [← List.ofFn_getElem_eq_map g.edges
    (PlanarHom.Complexity.MixedCode.binaryValue g.vertices 1 (fun _ => M) assignment)]
  simp [toGraphCode, PlanarHom.Complexity.GraphCode.toMultiGraph,
    PlanarHom.Complexity.MixedCode.binaryValue]
  congr 1
  apply congrArg List.ofFn
  funext edge
  have hv := valid.1 (g.edges.get edge) (List.get_mem _ _)
  have hlabel : (g.edges.get edge).2.2 = 0 := by omega
  have h : (g.edges.get edge).1 < g.vertices ∧
      (g.edges.get edge).2.1 < g.vertices ∧
      (g.edges.get edge).2.2 = 0 := ⟨hv.1, hv.2.1, hlabel⟩
  split_ifs with hcase
  · rfl
  · exact (hcase h).elim

/-- A valid source word becomes one checked local matrix query. -/
def MixedCode.toLocalCode (g : MixedCode) (valid : g.Valid 1 0) : Code :=
  GraphCode.toLocalCode (toGraphCode g) (toGraphCode_valid g valid)

/-- Exact value comparison for the input representation used by the source's
unweighted one-matrix theorem. -/
theorem MixedCode.toLocalCode_value
    {R : Type} [CommSemiring R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R)
    (g : MixedCode) (valid : g.Valid 1 0) :
    value M (toLocalCode g valid) =
      g.evaluate valid (fun _ => M) (fun i : Fin 0 => i.elim0) (fun _ => 1) := by
  exact (GraphCode.toLocalCode_value M (toGraphCode g)
    (toGraphCode_valid g valid)).trans
    (evaluate_one_binary_eq_graphCode M g valid).symm

end SymPlGH.Problem.GraphMatrix
