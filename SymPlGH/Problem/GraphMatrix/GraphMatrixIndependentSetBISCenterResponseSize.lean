module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenters
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.Tactic

/-!
# Source-paid size of the degree-two-center answer row

The declared source vertex count and each ordered edge occurrence are
paid for by the checked public graph word. Each power-of-two sample
uses at most `m²` right centers, so the complete natural answer row
has polynomial bit length in the source word.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity

/-- The exact ordered natural oracle transcript for the center-query
interpolation schedule `k = 0, ..., m`. -/
noncomputable def independentSetBISCenterAnswerRow
    (source : Code) : List ℕ :=
  List.ofFn fun index : Fin ((edgesOfCode source).length + 1) =>
    BipartiteIndependentSet.value
      (independentSetBISCenterQuery source index.val)

/-- The answer row has one entry more than the number of edges. -/
@[simp] theorem independentSetBISCenterAnswerRow_length
    (source : Code) :
    (independentSetBISCenterAnswerRow source).length =
      (edgesOfCode source).length + 1 := by
  simp [independentSetBISCenterAnswerRow]

end SymPlGH.Problem.GraphMatrix
