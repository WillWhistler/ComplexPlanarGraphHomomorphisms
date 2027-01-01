module

public import SymPlGH.Complexity.Structured.RationalEllipsoidFourBallInitialPacketProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedEllipsoidClockProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleFeasibilityProgram

/-!
# Costed normalized rational feasibility decision

The raw input carries equality rows, right-hand sides, and a column
marker frame. One machine constructs the 4·I adaptive packet, one
prints a unary clock from its retained source, and the source-paid
adaptive machine returns a Boolean answer.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedEllipsoidDecisionProgram.Q := ratBitEncoding
open RationalNormalizedEllipsoidDecisionProgram
abbrev RationalNormalizedEllipsoidDecisionProgram.QL := listBitEncoding Q
abbrev RationalNormalizedEllipsoidDecisionProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedEllipsoidDecisionProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedEllipsoidDecisionProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedEllipsoidDecisionProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedEllipsoidDecisionProgram.Raw := prodBitEncoding Basic UL
abbrev RationalNormalizedEllipsoidDecisionProgram.Source := prodBitEncoding Basic Extra
abbrev RationalNormalizedEllipsoidDecisionProgram.Shape := prodBitEncoding QL QLL
abbrev RationalNormalizedEllipsoidDecisionProgram.Ellipsoid := prodBitEncoding Shape UL
abbrev RationalNormalizedEllipsoidDecisionProgram.Status :=
  optionBitEncoding (optionBitEncoding unitBitEncoding)
abbrev RationalNormalizedEllipsoidDecisionProgram.Payload := prodBitEncoding Status Ellipsoid
private abbrev IterationState :=
  rationalEllipsoidAdaptiveOracleIterationStateEncoding

/-- Decide a normalized rational feasibility query from its complete
physical equality source and column frame. -/
noncomputable def rationalNormalizedEllipsoidDecisionProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Raw boolBitEncoding := by
  let packet := rationalEllipsoidFourBallInitialPacketProgram
  let source := (projectFirst Source Payload).comp packet
  let clock := (rationalNormalizedEllipsoidClockProgram Source).comp
    source
  exact rationalEllipsoidAdaptiveOracleFeasibilityProgram.comp
    (packet.fanout clock)

/-- The decision program runs the adaptive ellipsoid iteration from the `4 I` packet for the source
    clock and reports acceptance. -/
@[simp] theorem rationalNormalizedEllipsoidDecisionProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    rationalNormalizedEllipsoidDecisionProgram.run
        ((rows, rhs), markers) =
      rationalEllipsoidAdaptiveOracleFeasibilityProgram.run
        (rationalEllipsoidFourBallInitialPacketProgram.run
          ((rows, rhs), markers),
          (rationalNormalizedEllipsoidClockProgram Source).run
            ((rows, rhs), ([], markers))) := by
  simp [rationalNormalizedEllipsoidDecisionProgram]

end SymPlGH.Complexity.Structured
