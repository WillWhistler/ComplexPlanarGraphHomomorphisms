module

public import SymPlGH.Problem.Planar.PlanarHomComparison
public import PlanarHom.PlanarRibbonExistence

/-!
# Parallel-edge queries on public plane graphs

The copied PlanarHom ribbon theorem shows that replacing each edge
occurrence by a fixed number of parallel copies preserves the public
topological plane promise. The constructor retains loops, existing
parallel occurrences and isolated vertices; zero copies delete all
edge occurrences.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- Replace each edge occurrence by `copies` parallel occurrences in
its original position in the list. -/
noncomputable def PlaneGraphInput.parallel
    (input : PlaneGraphInput) (copies : ℕ) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    (input.val.toPlanarHomCode.parallel copies)
    (input.to_planar_hom_planar_valid.parallel copies)

/-- The planar homomorphism code of the parallel input has each edge copied. -/
@[simp] theorem PlaneGraphInput.parallel_toPlanarHomCode
    (input : PlaneGraphInput) (copies : ℕ) :
    (input.parallel copies).val.toPlanarHomCode =
      input.val.toPlanarHomCode.parallel copies := by
  exact PlaneGraphInput.ofPlanarHomPlanarValid_code _ _

/-- Taking parallel copies of the edges keeps the vertices. -/
@[simp] theorem PlaneGraphInput.parallel_vertices
    (input : PlaneGraphInput) (copies : ℕ) :
    (input.parallel copies).val.vertices = input.val.vertices := rfl

/-- The edge list of the parallel input repeats each edge the given number of times. -/
@[simp] theorem PlaneGraphInput.parallel_edges
    (input : PlaneGraphInput) (copies : ℕ) :
    (input.parallel copies).val.edges =
      PlanarHom.Complexity.repeatWords copies input.val.edges := rfl

/-- The parallel input with `k` copies has `k` times as many edges. -/
@[simp] theorem PlaneGraphInput.parallel_edgeCount
    (input : PlaneGraphInput) (copies : ℕ) :
    (input.parallel copies).val.edges.length =
      copies * input.val.edges.length := by
  simp only [PlaneGraphInput.parallel_edges,
    PlanarHom.Complexity.repeatWords_length]

end PlanarCounting.Statement
