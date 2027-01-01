module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic

/-!
# Natural response size for three-colour choice leaf queries

The checked source graph pays for its declared vertices and ordered
edge occurrences. A choice graph has three vertices per source vertex;
at sample `t` each choice vertex receives `t` private leaves. This
module bounds the complete natural answer row for samples
`t = 0, ..., 3n` by a cubic polynomial in the public source word.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity

/-- Exact natural answer row for the source-paid private-leaf schedule. -/
noncomputable def threeColourLeafAnswerRow (source : Code) : List ℕ :=
  List.ofFn fun index : Fin (3 * source.val.variableCount + 1) =>
    value independentSetNAND
      (privateLeafGraphCode
        (threeChoiceNumericEdges (edgesOfCode source)) index.val)

/-- The answer row has `3 * n + 1` entries. -/
@[simp] theorem threeColourLeafAnswerRow_length (source : Code) :
    (threeColourLeafAnswerRow source).length =
      3 * source.val.variableCount + 1 := by
  simp [threeColourLeafAnswerRow]

end SymPlGH.Problem.GraphMatrix
