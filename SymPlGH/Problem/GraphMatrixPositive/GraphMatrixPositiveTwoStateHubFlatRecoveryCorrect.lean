module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubRecoveryCorrect
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFlatReshape
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateGridNormalizationProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFlatRecoveryProgram
public import SymPlGH.Complexity.Structured.RationalNaturalCast

/-!
# Flat-oracle recovery for the equal-diagonal hub chart

The public query row is flat and natural-valued. The source-paid
reshape and normalizer produce the rectangular rational grid used by
the two-stage coefficient theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

/-- Normalizing the official natural hub grid gives the semantic
sample at each source-scheduled `(k,t)` position. -/
theorem equalDiagonalHubNormalizationProgram_oracleGrid
    (a b : ℕ) (source : Code) :
    (positiveTwoStateNaturalGridNormalizationProgram a b a true).run
      (source,
        positiveTwoStateOracleGrid
          (positiveTwoStateMatrix a b a)
          twoStateHubCode source) =
      List.ofFn (fun k : Fin ((edgesOfCode source).length + 1) =>
        List.ofFn (fun t : Fin
          (2 * (edgesOfCode source).length + 1) =>
            equalDiagonalHubNormalizedAnswer a b source
              k.val t.val)) := by
  rw [positiveTwoStateNaturalGridNormalizationProgram_equal_run]
  unfold positiveTwoStateOracleGrid
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn, List.get_ofFn]
  apply List.ofFn_inj.mpr
  funext k
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn, List.get_ofFn]
  apply List.ofFn_inj.mpr
  funext t
  simp [equalDiagonalHubNormalizedAnswer, equalDiagonalHubScale]

/-- The costed flat-source recovery program returns the ordinary
independent-set value on the exact official hub-oracle transcript. -/
theorem positiveTwoStateFlatRecoveryProgram_hub_oracle
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hrank : a ^ 2 ≠ b ^ 2) (source : Code) :
    (positiveTwoStateFlatRecoveryProgram a b a true
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)
      (equalDiagonalTheta a b)).run
        (source,
          (twoStateHubCodeRowProgram.run source).map
            (value (positiveTwoStateMatrix a b a))) =
      value independentSetNAND source := by
  rw [positiveTwoStateFlatRecoveryProgram_run]
  rw [positiveTwoStateNaturalFlatReshapeProgram_hub_oracleGrid]
  rw [equalDiagonalHubNormalizationProgram_oracleGrid]
  have hrecover := equalDiagonalHubRecovery_correct
    a b ha hb hrank source
  have hrecover' :
      (twoStageCoefficientGridProgram (equalDiagonalTheta a b)).run
        (((positiveTwoStateNodeRowsProgram
            (equalDiagonalTheta a b)
            (equalDiagonalSelectedRatio a b)).run source).1,
         ((positiveTwoStateNodeRowsProgram
            (equalDiagonalTheta a b)
            (equalDiagonalSelectedRatio a b)).run source).2,
         List.ofFn (fun k : Fin ((edgesOfCode source).length + 1) =>
           List.ofFn (fun t : Fin
             (2 * (edgesOfCode source).length + 1) =>
               equalDiagonalHubNormalizedAnswer a b source
                 k.val t.val))) =
          ((value independentSetNAND source : ℕ) : ℚ) := by
    simpa [positiveTwoStateNodeRowsProgram_run] using hrecover
  rw [hrecover']
  exact rationalNumeratorToNatural_natCast _

end SymPlGH.Problem.GraphMatrix
