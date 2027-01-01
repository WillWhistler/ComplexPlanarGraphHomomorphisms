module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafRecoveryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafInterpolation

/-!
# Exact readout of the checked private-leaf oracle row

The source-paid nodes and coefficient index of the costed recovery
program match the semantic leaf polynomial. On the official natural
oracle values, the program returns the original rational graph
three-colouring value in its fixed exact presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

/-- The node row program returns the leaf nodes. -/
theorem threeColourLeafNodeRowProgram_eq_nodes
    (source : Code) :
    threeColourLeafNodeRowProgram.run source =
      threeChoiceLeafNodes source := by
  rw [threeColourLeafNodeRowProgram_run]
  apply List.ext_getElem
  · simp [threeChoiceLeafNodes, Nat.mul_comm]
  · intro index hleft hright
    simp only [List.getElem_map, List.getElem_range,
      threeChoiceLeafNodes, List.getElem_ofFn,
      threeChoiceLeafNode]

/-- The oracle answers are the values of the leaf polynomial at the leaf nodes. -/
theorem threeColourLeafOracleAnswers_rationalSamples
    (source : Code) :
    ((List.ofFn fun index : Fin (source.val.variableCount * 3 + 1) =>
      value independentSetNAND
        (privateLeafGraphCode
          (threeChoiceNumericEdges (edgesOfCode source))
          index.val)).map naturalToRational.run) =
      List.ofFn fun index : Fin (threeChoiceLeafNodes source).length =>
        (threeChoiceLeafRationalPolynomial source).eval
          ((threeChoiceLeafNodes source).get index) := by
  simp only [threeChoiceLeafNodes_length]
  rw [List.map_ofFn]
  congr 1
  funext index
  simp only [Function.comp_apply]
  rw [naturalToRational_run,
    threeChoiceLeafQuery_rationalSample]
  simp only [threeChoiceLeafNodes, List.get_ofFn]
  congr 1

/-- Exact official answer-row recovery in the fixed presentation. -/
theorem threeColourLeafRecoveryProgram_oracle
    (source : Code) :
    threeColourLeafRecoveryProgram.run
      (source,
        List.ofFn fun index : Fin
          (source.val.variableCount * 3 + 1) =>
          value independentSetNAND
            (privateLeafGraphCode
              (threeChoiceNumericEdges (edgesOfCode source))
              index.val)) =
      value threeColouringMatrix source := by
  rw [threeColourLeafRecoveryProgram_run,
    threeColourLeafNodeRowProgram_eq_nodes,
    threeColourLeafOracleAnswers_rationalSamples source]
  have hindex : 2 * source.val.variableCount <
      (threeChoiceLeafNodes source).length := by
    rw [threeChoiceLeafNodes_length]
    omega
  rw [rationalLagrangeCoefficientProgram_correct
    (threeChoiceLeafNodes source)
    (threeChoiceLeafRationalPolynomial source)
    (threeChoiceLeafNodes_nodup source)
    (by simpa [threeChoiceLeafNodes_length] using
      threeChoiceLeafRationalPolynomial_degree_lt source)
    ⟨2 * source.val.variableCount, hindex⟩]
  change threeColouringPresentation.rationalScalarProgram.run
      ((threeChoiceLeafRationalPolynomial source).coeff
        (2 * source.val.variableCount)) =
    value threeColouringMatrix source
  have hcoeff :
      (threeChoiceLeafRationalPolynomial source).coeff
        (2 * source.val.variableCount) =
      value threeColouringMatrix source := by
    simpa [Nat.mul_comm] using
      threeChoiceLeafRationalPolynomial_coeff source
  rw [hcoeff]
  simp [threeColouringPresentation,
    SymPlGH.Problem.Potts.rationalPottsPresentation]

end SymPlGH.Problem.GraphMatrix
