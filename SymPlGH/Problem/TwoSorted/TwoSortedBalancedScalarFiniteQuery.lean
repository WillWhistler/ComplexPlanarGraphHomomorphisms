module

public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedScalarProgram
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# One-query recovery for a fixed scalar per source vertex

The source program computes a graph and an official target query at
polynomial bit cost. If the target value is a fixed scalar raised to the
number of source vertices times the source value, the recovery program
divides its one oracle answer by that exact field power.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Read the exact numeric graph from a proof-erased one-table source word. -/
def singleResidueGraphProgram {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P) :
    Program (SingleResidueInput R) GraphCode
      (singleResidueBits R) graphNumericEncoding :=
  (PlaneInput.publicToNumericProgram.comp
    (fieldedGraphProgram P)).restrictInput (predicate := R.SingleLaw)

/-- The graph program returns the graph of a single residue input. -/
@[simp] theorem singleResidueGraphProgram_run {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (input : SingleResidueInput R) :
    (singleResidueGraphProgram P R).run input = input.val.graph.val := by
  change PlaneInput.publicToNumericProgram.run
    ((fieldedGraphProgram P).run input.val) = input.val.graph.val
  rw [fieldedGraphProgram_run]
  rfl

end SymPlGH.TwoSorted
