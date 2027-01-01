module

public import SymPlGH.Problem.ParallelValue
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import PlanarHom.MixedParallelMachines

/-!
# The one-label source parallel compiler and public graph code

Every valid one-label mixed edge has label zero. Repeating that label
therefore repeats every underlying edge occurrence, in the same order
as the public GH parallel constructor.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

/-- Forgetting the unique label after the physical source parallel
compiler gives literal occurrence-major public edge replication. -/
theorem mixedParallel_underlying
    (g : MixedCode) (h : g.Valid 1 0) (copies : ℕ) :
    (g.parallelLabel 0 copies).underlying =
      g.underlying.parallel copies := by
  change (⟨g.vertices,
    (g.parallelLabel 0 copies).edges.map
      (fun edge => (edge.1, edge.2.1))⟩ :
      PlanarHom.Complexity.GraphCode) =
    ⟨g.vertices,
      repeatWords copies
        (g.edges.map (fun edge => (edge.1, edge.2.1)))⟩
  congr 1
  rw [MixedCode.parallelLabel_edges_eq]
  simp only [repeatWords, List.map_flatMap, List.map_replicate,
    List.flatMap_map, Function.comp_def]
  apply List.flatMap_congr
  intro edge he
  have hzero : edge.2.2 = 0 := by
    have hv := (h.1 edge he).2.2
    omega
  simp [MixedCode.selectedCount, hzero]

/-- The source mixed-code parallel query has exactly the public
parallel graph code, including zero copies. -/
theorem PlaneGraphInput.parallel_sourceCode
    (input : PlaneGraphInput) (copies : ℕ) :
    ((input.toPlanarHomMixedInput.val).parallelLabel 0 copies).underlying =
      (input.parallel copies).val.toPlanarHomCode := by
  rw [mixedParallel_underlying _
    input.toPlanarHomMixedInput.property.1 copies]
  change (input.val.toPlanarHomMixedCode.underlying).parallel copies =
    (input.parallel copies).val.toPlanarHomCode
  rw [GraphCode.toPlanarHomMixedCode_underlying]
  exact (PlaneGraphInput.parallel_toPlanarHomCode input copies).symm

end PlanarCounting.Statement
