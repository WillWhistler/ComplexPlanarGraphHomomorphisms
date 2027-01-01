module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColouringProperCount

/-!
# The three-colour graph value as a leaf-polynomial coefficient

The generic one-hot graph construction reads the ordered edges of any
checked graph-matrix source. Its private-leaf polynomial has the source
three-colouring value as coefficient `2n`, with no simplicity or
connectedness assumption on the source graph.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- The same coefficient equation for every checked public source
graph, preserving its declared isolated vertices and edge occurrences. -/
theorem threeChoicePrivateLeafPolynomial_coeff_eq_checkedValue
    (source : Code) :
    ((privateLeafPolynomial
      (threeChoiceNumericEdges (edgesOfCode source))).coeff
        (source.val.variableCount * 2) : ℚ) =
      value threeColouringMatrix source := by
  rw [threeChoicePrivateLeafPolynomial_coeff,
    threeColouringGraphValue_eq_properCard]

end SymPlGH.Problem.GraphMatrix
