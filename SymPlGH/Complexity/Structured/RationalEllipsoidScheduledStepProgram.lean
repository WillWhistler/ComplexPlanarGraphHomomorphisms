module

public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram

/-!
# Scheduled rational central-cut step

This standard-TM2 program composes the outer precision printer with
one finite-precision central-cut update. The complete source contains
the rational center and shape, the cut normal, the inner precision
list, and one unit marker per completed cut.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalEllipsoidScheduledStepProgram.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidScheduledStepProgram
abbrev RationalEllipsoidScheduledStepProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidScheduledStepProgram.NL := listBitEncoding natBitEncoding
abbrev RationalEllipsoidScheduledStepProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidScheduledStepProgram.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidScheduledStepProgram.Control := prodBitEncoding QL (prodBitEncoding NL UL)
abbrev RationalEllipsoidScheduledStepProgram.Input := prodBitEncoding Shape Control

/-- One central-cut update whose outer dyadic precision is computed
from its own physical source. -/
noncomputable def rationalEllipsoidScheduledStepProgram :
    Program
      ((List ℚ × List (List ℚ)) ×
        (List ℚ × (List ℕ × List Unit)))
      (List ℚ × List (List ℚ))
      Input Shape := by
  let state := projectFirst Shape Control
  let control := projectSecond Shape Control
  let center := (projectFirst QL QLL).comp state
  let normal :=
    (projectFirst QL (prodBitEncoding NL UL)).comp
      control
  let resources :=
    (projectSecond QL (prodBitEncoding NL UL)).comp
      control
  let inner := (projectFirst NL UL).comp resources
  let completed := (projectSecond NL UL).comp resources
  let outer :=
    rationalEllipsoidOuterPrecisionProgram.comp
      (center.fanout completed)
  let centralInput :=
    state.fanout
      (normal.fanout
        (inner.fanout outer))
  exact rationalEllipsoidCentralStepProgram.comp
    centralInput

/-- The scheduled machine runs exactly the source-paid central step. -/
theorem rationalEllipsoidScheduledStepProgram_run
    (center : List ℚ)
    (shape : List (List ℚ))
    (normal : List ℚ)
    (inner : List ℕ)
    (completed : List Unit) :
    rationalEllipsoidScheduledStepProgram.run
        ((center, shape),
          (normal, (inner, completed))) =
      rationalEllipsoidCentralStepProgram.run
        ((center, shape),
          (normal,
            (inner,
              rationalEllipsoidOuterPrecisionProgram.run
                (center, completed)))) := by
  simp [rationalEllipsoidScheduledStepProgram]

end SymPlGH.Complexity.Structured
