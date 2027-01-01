module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagZeroLabelNullaryProgram
/-!
# Costed zero-label positive-arity infeasibility branch

After physical shape and tuple-row validation, a zero label alphabet
and any positive-arity vertex force that vertex's local mass to zero.
The source-paid guard recognizes this exact branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Raw_finiteNetworkFlagZeroLabelPositiveArityProgram := finiteNetworkFlagRawInputEncoding
abbrev B_finiteNetworkFlagZeroLabelPositiveArityProgram := boolBitEncoding

/-- Complement the costed all-nullary test. -/
noncomputable def finiteNetworkFlagRawSomePositiveArityProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagZeroLabelPositiveArityProgram B_finiteNetworkFlagZeroLabelPositiveArityProgram :=
  (ofFiniteDomain B_finiteNetworkFlagZeroLabelPositiveArityProgram B_finiteNetworkFlagZeroLabelPositiveArityProgram Bool.not).comp
    finiteNetworkFlagRawAllNullaryProgram

/-- The positive arity test is the negation of the all-nullary test. -/
@[simp] theorem finiteNetworkFlagRawSomePositiveArityProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawSomePositiveArityProgram.run input =
      ! finiteNetworkFlagRawAllNullaryProgram.run input := rfl

/-- Require a closed well-formed source, bound-checked tuple rows,
no label markers and some positive-arity vertex. -/
noncomputable def finiteNetworkFlagRawZeroLabelPositiveArityProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagZeroLabelPositiveArityProgram B_finiteNetworkFlagZeroLabelPositiveArityProgram :=
  andBoolProgram.comp
    ((andBoolProgram.comp
      ((andBoolProgram.comp
        (finiteNetworkFlagRawShapeCheckProgram.fanout
          finiteNetworkFlagRawRowsCheckProgram)).fanout
        finiteNetworkFlagRawNoLabelsProgram)).fanout
      finiteNetworkFlagRawSomePositiveArityProgram)

/-- The zero-label positive-arity test is the conjunction of the shape check, the rows check, the
    absence of labels, and some vertex having positive arity. -/
@[simp] theorem finiteNetworkFlagRawZeroLabelPositiveArityProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawZeroLabelPositiveArityProgram.run input =
      (((finiteNetworkFlagRawShapeCheckProgram.run input &&
        finiteNetworkFlagRawRowsCheckProgram.run input) &&
        finiteNetworkFlagRawNoLabelsProgram.run input) &&
        finiteNetworkFlagRawSomePositiveArityProgram.run input) := by
  simp [finiteNetworkFlagRawZeroLabelPositiveArityProgram]

end SymPlGH.Bridge
