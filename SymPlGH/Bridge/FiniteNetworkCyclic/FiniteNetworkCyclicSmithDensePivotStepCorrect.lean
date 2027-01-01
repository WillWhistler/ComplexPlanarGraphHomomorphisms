module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotStepProgram

/-!
# Canonical and coset invariants of one dense Smith pivot step

On the strict-minimum branch, the selected pivot is relocated and
both physical suffix sweeps run with source-paid caps. The resulting
matrix and coset remain canonical, retain their dimensions, and
represent the same solution set as each other.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

attribute [local irreducible] densePivotStepProgram
  denseClearRowSuffixProgram denseClearColumnSuffixProgram
  densePivotRelocateCosetProgram

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
