module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateLeafRecoveryCorrect
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFlatReshape
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFlatRecoveryProgram

/-!
# Exact recovery from the flat degree-leaf oracle transcript

The source-only query row is in outer `k`, inner `t` order. Its natural
oracle answers are reshaped using the printed dimensions, divided by
their nonzero inactive factors, and interpolated on the printed power
nodes. The final rational value is the natural independent-set count.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

/-- The full physical component chain recovers the ordinary
independent-set count from the flat row of exact degree-leaf answers.
This theorem is independent of the choice of a wrapper `Program` for
the component composition. -/
theorem positiveTwoStateLeafFlatRecovery_oracle
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiag : a ≠ c) (hrank : a * c ≠ b * b)
    (source : Code) :
    let nodes := (positiveTwoStateNodeRowsProgram
      (positiveTwoStateLeafRatio a b c)
      (positiveTwoStateEdgeRatio a b c)).run source
    let flatAnswers :=
      (twoStateDegreeLeafQueryRowProgram.run source).map
        (value (positiveTwoStateMatrix a b c))
    let reshaped :=
      positiveTwoStateNaturalFlatReshapeProgram.run
        (source, flatAnswers)
    rationalNumeratorToNatural.run
      ((twoStageCoefficientGridProgram
        (positiveTwoStateTheta a b)).run
          (nodes.1, nodes.2,
            (positiveTwoStateNaturalGridNormalizationProgram
              a b c false).run reshaped)) =
      ordinaryIS source := by
  intro nodes flatAnswers reshaped
  have hreshape :=
    positiveTwoStateNaturalFlatReshapeProgram_degreeLeaf_oracleGrid
      a b c source
  have hnormalize :=
    positiveTwoStateLeafGridNormalization_oracle a b c source
  have hrecover := positiveTwoStateLeafPrintedNodeGrid_recover
    a b c ha hb hc hdiag hrank source
  have hreshaped : reshaped =
      (source, positiveTwoStateOracleGrid
        (positiveTwoStateMatrix a b c)
          twoStateDegreeLeafCode source) := by
    simpa only [reshaped, flatAnswers] using hreshape
  have houterLength : nodes.1.length =
      (edgesOfCode source).length + 1 := by
    simp only [nodes, positiveTwoStateNodeRowsProgram_run,
      List.length_map, List.length_range]
  have hinnerLength : nodes.2.length =
      2 * (edgesOfCode source).length + 1 := by
    simp only [nodes, positiveTwoStateNodeRowsProgram_run,
      List.length_map, List.length_range]
  have hnormalized :
      (positiveTwoStateNaturalGridNormalizationProgram
        a b c false).run reshaped =
      List.ofFn (fun k : Fin nodes.1.length =>
        List.ofFn (fun t : Fin nodes.2.length =>
          positiveTwoStateLeafNormalizedSample
            a b c source k.val t.val)) := by
    rw [houterLength, hinnerLength]
    rw [hreshaped]
    simpa only [positiveTwoStateOracleGrid] using hnormalize
  have hgrid :
      (twoStageCoefficientGridProgram
        (positiveTwoStateTheta a b)).run
          (nodes.1, nodes.2,
            (positiveTwoStateNaturalGridNormalizationProgram
              a b c false).run reshaped) =
      (ordinaryIS source : ℚ) := by
    rw [hnormalized]
    exact hrecover
  rw [hgrid]
  exact rationalNumeratorToNatural_natCast _

/-- The costed flat recovery machine returns the ordinary independent-
set count on the exact official degree-leaf answer row. -/
theorem positiveTwoStateFlatRecoveryProgram_leaf_oracle
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiag : a ≠ c) (hrank : a * c ≠ b * b)
    (source : Code) :
    (positiveTwoStateFlatRecoveryProgram a b c false
      (positiveTwoStateLeafRatio a b c)
      (positiveTwoStateEdgeRatio a b c)
      (positiveTwoStateTheta a b)).run
        (source,
          (twoStateDegreeLeafQueryRowProgram.run source).map
            (value (positiveTwoStateMatrix a b c))) =
      ordinaryIS source := by
  rw [positiveTwoStateFlatRecoveryProgram_run]
  exact positiveTwoStateLeafFlatRecovery_oracle
    a b c ha hb hc hdiag hrank source

end SymPlGH.Problem.GraphMatrix
