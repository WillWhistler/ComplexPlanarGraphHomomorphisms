module

public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleCappedFoldProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid finite adaptive oracle fold

The complete public input includes the retained inequality source,
initial ellipsoid state, and a physically supplied list of unit clock
markers. A fixed monomial in this input's bit length prints the unary
payload cap for the total capped fold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalEllipsoidAdaptiveOracleSourceFoldProgram.IterationStateType :=
  ((List (List ℚ) × List ℚ) ×
    (List (List ℚ) × List Unit)) ×
    (Option (Option Unit) ×
      ((List ℚ × List (List ℚ)) × List Unit))
open RationalEllipsoidAdaptiveOracleSourceFoldProgram

abbrev RationalEllipsoidAdaptiveOracleSourceFoldProgram.IterationEncoding :=
  rationalEllipsoidAdaptiveOracleIterationStateEncoding

abbrev RationalEllipsoidAdaptiveOracleSourceFoldProgram.Input :=
  inputEncoding IterationEncoding unitBitEncoding

/-- A costed adaptive fold with a unary payload cap computed from the
complete framed source and physical clock. -/
noncomputable def rationalEllipsoidAdaptiveOracleSourceFold
    (capConstant capExponent : ℕ) :
    Program
      (IterationStateType × List Unit)
      IterationStateType
      Input IterationEncoding := by
  let initial :=
    projectFirst IterationEncoding
      (listBitEncoding unitBitEncoding)
  let clock :=
    projectSecond IterationEncoding
      (listBitEncoding unitBitEncoding)
  let cap :=
    physicalMonomialBudget Input capConstant capExponent
  let packet := (cap.fanout initial).fanout clock
  exact (projectSecond unaryNatBitEncoding IterationEncoding).comp
    (rationalEllipsoidAdaptiveOracleCappedFold.comp packet)

/-- The source-paid fold runs the capped fold with the cap printed from the input size. -/
@[simp] theorem rationalEllipsoidAdaptiveOracleSourceFold_run
    (capConstant capExponent : ℕ)
    (initial : IterationStateType)
    (clock : List Unit) :
    (rationalEllipsoidAdaptiveOracleSourceFold
      capConstant capExponent).run (initial, clock) =
      (rationalEllipsoidAdaptiveOracleCappedFold.run
        ((capConstant *
            (Input.size (initial, clock) + 1) ^ capExponent,
          initial), clock)).2 := by
  change (rationalEllipsoidAdaptiveOracleCappedFold.run
      (((physicalMonomialBudget Input
        capConstant capExponent).run (initial, clock),
        initial), clock)).2 = _
  rw [physicalMonomialBudget_run]

/-- A physical prefix bound certifies exact execution of the typed
three-outcome recurrence by the source-paid program. -/
theorem rationalEllipsoidAdaptiveOracleSourceFold_exact_of_prefixBound
    (capConstant capExponent : ℕ)
    (initial : IterationStateType)
    (clock : List Unit)
    (hprefix : ∀ consumed remaining,
      clock = consumed ++ remaining →
      IterationEncoding.size
        (rationalEllipsoidAdaptiveOracleIterate
          consumed initial) ≤
        capConstant *
          (Input.size (initial, clock) + 1) ^ capExponent) :
    (rationalEllipsoidAdaptiveOracleSourceFold
      capConstant capExponent).run (initial, clock) =
      rationalEllipsoidAdaptiveOracleIterate
        clock initial := by
  rw [rationalEllipsoidAdaptiveOracleSourceFold_run]
  exact congrArg Prod.snd
    (rationalEllipsoidAdaptiveOracleCappedFold_exact_of_prefixBound
      initial clock
      (capConstant *
        (Input.size (initial, clock) + 1) ^ capExponent)
      hprefix)

end SymPlGH.Complexity.Structured
