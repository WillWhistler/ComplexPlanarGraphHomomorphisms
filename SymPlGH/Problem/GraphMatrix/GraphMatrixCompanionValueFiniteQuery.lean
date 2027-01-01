module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCompanionValueReduction
public import SymPlGH.Bridge.GraphMatrixAdaptiveComponentHardnessTransfer
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Costed companion-value reduction and adaptive transfer

For a strictly positive exact table, any second fixed table that
preserves its finite entry-product relations reduces by a nonadaptive
structured finite query to the first table. Guarded adaptive
composition then transfers hardness from the second table to the
first under the same exact presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Complete costed query and recovery for one fixed relation-
preserving companion table. -/
noncomputable def graphCompanionValueFiniteQuery
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (hrelation : PreservesEntryProductRelations M B) :
    StructuredFiniteQuery bitEncoding bitEncoding
      P.bitEncoding P.bitEncoding (value B) (value M) where
  queries := (graphProductFiberMomentQueryProgram P M).run
  recover source answers :=
    (graphCompanionValueRecoveryProgram P M B).run
      (source, answers)
  correct source := graphCompanionValueRecoveryProgram_correct
    P M B realize hpositive hrelation source
  queryProgram := graphProductFiberMomentQueryProgram P M
  recoveryProgram := graphCompanionValueRecoveryProgram P M B
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- Adaptive graph-matrix hardness of a fixed companion table
transfers through the exact count-fiber interpolation reduction. -/
theorem graphMatrixStructuredTuringHard_of_positive_companion
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (hrelation : PreservesEntryProductRelations M B)
    (hsource : GraphMatrixStructuredTuringHard P B) :
    GraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize
    (graphCompanionValueFiniteQuery P M B realize hpositive hrelation)
    [] (graphMatrixValue_polynomialOutputSize P M)⟩

end SymPlGH.Problem.GraphMatrix
