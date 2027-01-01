module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalitySourceProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedEqualityInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedClearedRowInequalitiesProgram
public import SymPlGH.Core.Rational.RationalNormalizedInequalitySystem
public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import SymPlGH.Complexity.Structured.RationalListSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Real
public import SymPlGH.Complexity.Structured.RationalNormalizedCoordinateInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedMassInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedInputGapProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedInputGapProgram
public import SymPlGH.Bridge.Rational.RationalAugmentedRowsFinite
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology
public import SymPlGH.Bridge.Rational.RationalNormalizedBoundaryInequalitiesFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedEqualityInequalitiesFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedJoinedInputGapFinite
/-!
# Typed readout of the complete normalized inequality source

The physical source lists all named half-gap inequalities in column,
equality-row and mass order. The equality list has two consecutive
orientations for each original rational row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev RationalNormalizedFullInequalitySourceFinite.Q := ratBitEncoding
open RationalNormalizedFullInequalitySourceFinite
abbrev RationalNormalizedFullInequalitySourceFinite.QL := listBitEncoding Q

private theorem zip_ofFn {α β : Type} {m : ℕ}
    (first : Fin m → α) (second : Fin m → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun row : Fin m => (first row, second row) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

/-- On a typed rational equality system, the complete source program
prints exactly the named finite half-gap inequality list. -/
theorem rationalNormalizedFullInequalitySourceProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedFullInequalitySourceProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b),
          ([], List.replicate n ())) =
      (List.ofFn fun j : Fin n =>
        (List.ofFn
            (normalizedInequalityCoefficients A b
              (.coordinate j)),
          normalizedInequalityHalfGapRHS A b
            (.coordinate j))) ++
      (List.ofFn fun row : Fin m =>
        [(List.ofFn
            (normalizedInequalityCoefficients A b
              (.rowUpper row)),
            normalizedInequalityHalfGapRHS A b
              (.rowUpper row)),
         (List.ofFn
            (normalizedInequalityCoefficients A b
              (.rowLower row)),
            normalizedInequalityHalfGapRHS A b
              (.rowLower row))]).flatten ++
      [(List.ofFn
          (normalizedInequalityCoefficients A b .massUpper),
          normalizedInequalityHalfGapRHS A b .massUpper),
       (List.ofFn
          (normalizedInequalityCoefficients A b .massLower),
          normalizedInequalityHalfGapRHS A b .massLower)] := by
  rw [rationalNormalizedFullInequalitySourceProgram_run,
    rationalNormalizedJoinedSourceProgram_run,
    rationalNormalizedJoinedHalfInputGapProgram_unit]
  simp only [List.append_nil, List.length_nil,
    List.replicate_zero, List.length_replicate]
  simp only [List.dropLast_concat]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    QL Q 0 _ _ (by simp)]
  rw [zip_ofFn]
  rw [rationalNormalizedCoordinateInequalitiesProgram_finite
      A b (rationalNormalizedInputGap A b / 2),
    rationalNormalizedEqualityInequalitiesProgram_halfGap,
    rationalNormalizedMassInequalitiesProgram_finite
      A b (rationalNormalizedInputGap A b / 2)]
  rfl

end SymPlGH.Bridge
