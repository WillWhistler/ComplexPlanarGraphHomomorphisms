module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateLeafFlatRecoveryCorrect
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubFlatRecoveryCorrect
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateQueryResponseSize
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRectangularRankMinor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOrdinaryIndependentSetHardSource
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Sharp hardness of positive symmetric two-state rank-two matrices

For every fixed positive natural table `[[a,b],[b,c]]` with
`ac ≠ b²`, a nonadaptive source-only rectangular grid reduces
ordinary independent-set counting to its checked graph-matrix value.
Unequal diagonals use degree-weighted private leaves; equal diagonals
use a spin-flip hub. Both complete query rows, exact natural recovery
programs, and natural response transcripts have source-paid standard-
TM2 polynomial certificates.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Reduction.Exact
open SymPlGH.Statement

/-- The unequal-diagonal degree-leaf chart as a costed nonadaptive
reduction from ordinary independent sets. -/
noncomputable def ordinaryISToPositiveTwoStateLeafStructuredFiniteQuery
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiag : a ≠ c) (hrank : a * c ≠ b * b) :
    StructuredFiniteQuery bitEncoding bitEncoding
      natBitEncoding natBitEncoding ordinaryIS
      (value (positiveTwoStateMatrix a b c)) where
  queries := twoStateDegreeLeafQueryRowProgram.run
  recover source answers :=
    (positiveTwoStateFlatRecoveryProgram a b c false
      (positiveTwoStateLeafRatio a b c)
      (positiveTwoStateEdgeRatio a b c)
      (positiveTwoStateTheta a b)).run (source, answers)
  correct source :=
    positiveTwoStateFlatRecoveryProgram_leaf_oracle
      a b c ha hb hc hdiag hrank source
  queryProgram := twoStateDegreeLeafQueryRowProgram
  recoveryProgram :=
    positiveTwoStateFlatRecoveryProgram a b c false
      (positiveTwoStateLeafRatio a b c)
      (positiveTwoStateEdgeRatio a b c)
      (positiveTwoStateTheta a b)
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The equal-diagonal hub chart as a costed nonadaptive reduction
from ordinary independent sets. -/
noncomputable def ordinaryISToPositiveTwoStateHubStructuredFiniteQuery
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hrank : a ^ 2 ≠ b ^ 2) :
    StructuredFiniteQuery bitEncoding bitEncoding
      natBitEncoding natBitEncoding ordinaryIS
      (value (positiveTwoStateMatrix a b a)) where
  queries := twoStateHubCodeRowProgram.run
  recover source answers :=
    (positiveTwoStateFlatRecoveryProgram a b a true
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)
      (equalDiagonalTheta a b)).run (source, answers)
  correct source := by
    change (positiveTwoStateFlatRecoveryProgram a b a true
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)
      (equalDiagonalTheta a b)).run
        (source,
          (twoStateHubCodeRowProgram.run source).map
            (value (positiveTwoStateMatrix a b a))) =
      ordinaryIS source
    exact positiveTwoStateFlatRecoveryProgram_hub_oracle
      a b ha hb hrank source
  queryProgram := twoStateHubCodeRowProgram
  recoveryProgram :=
    positiveTwoStateFlatRecoveryProgram a b a true
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)
      (equalDiagonalTheta a b)
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- Every positive rank-two fixed natural two-state table has one
costed nonadaptive reduction, selected by its fixed diagonal data. -/
noncomputable def ordinaryISToPositiveTwoStateStructuredFiniteQuery
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrank : a * c ≠ b * b) :
    StructuredFiniteQuery bitEncoding bitEncoding
      natBitEncoding natBitEncoding ordinaryIS
      (value (positiveTwoStateMatrix a b c)) := by
  by_cases hdiag : a = c
  · subst c
    have hrankSquare : a ^ 2 ≠ b ^ 2 := by
      simpa only [pow_two] using hrank
    exact ordinaryISToPositiveTwoStateHubStructuredFiniteQuery
      a b ha hb hrankSquare
  · exact ordinaryISToPositiveTwoStateLeafStructuredFiniteQuery
      a b c ha hb hc hdiag hrank

/-- Sharp hardness in the standard-TM2 nonadaptive finite-query model
for the exact fixed positive symmetric natural matrix. -/
def PositiveTwoStateStructuredSharpPHard (a b c : ℕ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredFiniteQuery
      bitstringEncoding bitEncoding
      natBitEncoding natBitEncoding
      problem.count (value (positiveTwoStateMatrix a b c)))

/-- Every fixed positive symmetric rank-two natural two-state
graph-matrix problem is sharply `#P`-hard. -/
theorem positive_two_state_structured_sharp_p_hard
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrank : a * c ≠ b * b) :
    PositiveTwoStateStructuredSharpPHard a b c := by
  intro problem
  obtain ⟨initial⟩ := ordinary_is_sharp_p_complete problem
  exact ⟨(ordinaryISToPositiveTwoStateStructuredFiniteQuery
    a b c ha hb hc hrank).comp initial⟩

end SymPlGH.Problem.GraphMatrix
