module

public import SymPlGH.Bridge.Rational.RationalNormalizedEllipsoidClockFinite
public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedInputGapProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedInputGapProgram
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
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
public import SymPlGH.Bridge.Rational.RationalAugmentedRowsFinite
public import SymPlGH.Bridge.Rational.RationalEllipsoidAdaptiveOracleSourceCapFinite
public import Mathlib.Tactic

/-!
# Raw-source adapter for the normalized ellipsoid clock

The adaptive LP source lists the original rational rows and RHS and
supplies one physical unit marker per column. This file compares its
size with the unit-augmented source used by the half-gap exponent.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical

private abbrev Q := ratBitEncoding
private abbrev QL := listBitEncoding Q
private abbrev QLL := listBitEncoding QL
private abbrev UL := listBitEncoding unitBitEncoding
private abbrev Basic := prodBitEncoding QLL QL
private abbrev Extra := prodBitEncoding QLL UL
private abbrev Raw := prodBitEncoding Basic Extra

private theorem zip_ofFn {α β : Type} {m : ℕ}
    (first : Fin m → α) (second : Fin m → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun row : Fin m =>
        (first row, second row) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

end SymPlGH.Bridge
