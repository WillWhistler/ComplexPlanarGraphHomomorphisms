module

public import SymPlGH.Problem.ParallelInput
public import PlanarHom.GraphParallelSemantics

/-!
# Value of a public parallel-edge query

Repeating each edge occurrence a fixed number of times evaluates the
entrywise power of the symmetric interaction on the original graph.
This identity includes zero copies, loops and isolated vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- Entrywise powering of a fixed symmetric GH interaction. -/
def Presentation.edgePower {q : ℕ} (P : Presentation q)
    (copies : ℕ) : Presentation q where
  field := P.field
  interaction := {
    table i j := P.interaction.table i j ^ copies
    symmetric i j := by rw [P.interaction.symmetric]
  }

/-- Public parallel-edge evaluation is exact entrywise powering. -/
theorem value_parallel_edges {q : ℕ} (P : Presentation q)
    (input : PlaneGraphInput) (copies : ℕ) :
    value P (input.parallel copies) =
      value (P.edgePower copies) input := by
  classical
  let g := input.val.toPlanarHomCode
  let hg : g.Valid := input.to_planar_hom_planar_valid.1
  have hparallel := PlanarHom.Complexity.GraphCode.evaluate_parallel
    g hg copies P.interaction.table (fun _ => 1)
  have hleft : value P (input.parallel copies) =
      (g.parallel copies).evaluate
        (g.parallel_valid copies hg)
        P.interaction.table (fun _ => 1) := by
    rw [value_eq_planarHom P]
    simp only [PlaneGraphInput.parallel_toPlanarHomCode]
    rfl
  have hright : g.evaluate hg
      (fun i j => P.interaction.table i j ^ copies)
      (fun _ => 1) = value (P.edgePower copies) input := by
    rw [value_eq_planarHom (P.edgePower copies)]
    rfl
  exact hleft.trans (hparallel.trans hright)

end SymPlGH.GHStatement
