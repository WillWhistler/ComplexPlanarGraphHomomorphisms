module

public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleSourceFoldProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Boolean readout of source-paid adaptive oracle iteration

The Boolean output is true exactly when the physical finite run
reports acceptance. Its correctness as a feasibility decision is
proved under a geometric containment hypothesis in a separate
finite bridge.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidAdaptiveOracleFeasibilityProgram
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.Source :=
  prodBitEncoding
    (prodBitEncoding QLL QL)
    (prodBitEncoding QLL UL)
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.EllipsoidState := prodBitEncoding Shape UL
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.Status :=
  optionBitEncoding (optionBitEncoding unitBitEncoding)
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.Payload := prodBitEncoding Status EllipsoidState
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.IterationState :=
  rationalEllipsoidAdaptiveOracleIterationStateEncoding
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.Input :=
  inputEncoding IterationState unitBitEncoding
abbrev RationalEllipsoidAdaptiveOracleFeasibilityProgram.IterationStateType :=
  ((List (List ℚ) × List ℚ) ×
    (List (List ℚ) × List Unit)) ×
    (Option (Option Unit) ×
      ((List ℚ × List (List ℚ)) × List Unit))

/-- Return true precisely on the accepted status of the
source-paid finite adaptive run. -/
noncomputable def rationalEllipsoidAdaptiveOracleFeasibilityProgram :
    Program
      (IterationStateType × List Unit)
      Bool Input boolBitEncoding := by
  let output := rationalEllipsoidAdaptiveOracleSourceFold 1048576 4
  let payload := (projectSecond Source Payload).comp output
  let status := (projectFirst Status EllipsoidState).comp payload
  let present := (optionIsSome
    (optionBitEncoding unitBitEncoding)).comp status
  exact (ofFiniteDomain boolBitEncoding boolBitEncoding
    Bool.not).comp present

/-- The feasibility program returns true exactly when the capped adaptive run ends in acceptance. -/
@[simp] theorem rationalEllipsoidAdaptiveOracleFeasibilityProgram_run
    (initial : ((List (List ℚ) × List ℚ) ×
        (List (List ℚ) × List Unit)) ×
      (Option (Option Unit) ×
        ((List ℚ × List (List ℚ)) × List Unit)))
    (clock : List Unit) :
    rationalEllipsoidAdaptiveOracleFeasibilityProgram.run
        (initial, clock) =
      !(((rationalEllipsoidAdaptiveOracleSourceFold
        1048576 4).run (initial, clock)).2.1.isSome) := by
  simp [rationalEllipsoidAdaptiveOracleFeasibilityProgram]

end SymPlGH.Complexity.Structured
