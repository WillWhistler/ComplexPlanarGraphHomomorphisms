module

public import SymPlGH.Problem.Planar.PlanarThreeColouringTwoWayConverterReducedFibre

/-!
# Vertex and full flag colourings of the physical two-way converter

Every proper colouring of the literal 52-dart plane map is a unique
colouring of its fourteen physical vertex orbits. The twenty-six
actual edge constraints are listed in the same order as the paired
numeric darts, so later fibre reductions cannot omit an edge.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- The exact twenty-six real edge inequalities. -/
def TwoWayConverterEdges (c : Fin 14 → Fin 3) : Prop :=
  c 0 ≠ c 4 ∧ c 0 ≠ c 5 ∧ c 1 ≠ c 9 ∧
  c 1 ≠ c 11 ∧ c 2 ≠ c 4 ∧ c 2 ≠ c 9 ∧
  c 2 ≠ c 10 ∧ c 3 ≠ c 5 ∧ c 3 ≠ c 11 ∧
  c 3 ≠ c 13 ∧ c 4 ≠ c 8 ∧ c 4 ≠ c 10 ∧
  c 5 ≠ c 6 ∧ c 5 ≠ c 7 ∧ c 5 ≠ c 12 ∧
  c 5 ≠ c 13 ∧ c 6 ≠ c 8 ∧ c 6 ≠ c 9 ∧
  c 7 ≠ c 9 ∧ c 7 ≠ c 12 ∧ c 8 ≠ c 9 ∧
  c 8 ≠ c 10 ∧ c 9 ≠ c 10 ∧ c 11 ≠ c 12 ∧
  c 11 ≠ c 13 ∧ c 12 ≠ c 13

instance (c : Fin 14 → Fin 3) : Decidable (TwoWayConverterEdges c) := by
  unfold TwoWayConverterEdges
  infer_instance

end SymPlGH.Problem
