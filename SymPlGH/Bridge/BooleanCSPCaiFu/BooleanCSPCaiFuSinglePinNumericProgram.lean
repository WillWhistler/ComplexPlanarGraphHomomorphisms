module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSinglePinRowsProgram
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeSerializer

/-!
# Paid complete numeric RawCode for one forced-one pin

The selected left-row index is a public binary natural. The fixed
right pin label is built into the program. It preserves all old
labels and edge IDs, appends one edge to the selected ordered left
row, appends one singleton right row, and increments the edge count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuSinglePinNumericProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuSinglePinNumericProgram := listBitEncoding N_booleanCSPCaiFuSinglePinNumericProgram
abbrev R_booleanCSPCaiFuSinglePinNumericProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuSinglePinNumericProgram.LR := listBitEncoding R_booleanCSPCaiFuSinglePinNumericProgram
open BooleanCSPCaiFuSinglePinNumericProgram
abbrev BooleanCSPCaiFuSinglePinNumericProgram.Sides := prodBitEncoding LR LR
abbrev Input_booleanCSPCaiFuSinglePinNumericProgram := prodBitEncoding rawCodeBitEncoding N_booleanCSPCaiFuSinglePinNumericProgram

/-- The complete numeric incidence writer is a composition of
standard-TM2 projections, indexed row replacement and framed append. -/
noncomputable def caiFuSinglePinNumericProgram (pinLabel : ℕ) :
    Program (RawCode × ℕ) NumericCode Input_booleanCSPCaiFuSinglePinNumericProgram numericCodeBitEncoding := by
  let raw : Program _ RawCode Input_booleanCSPCaiFuSinglePinNumericProgram rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding N_booleanCSPCaiFuSinglePinNumericProgram
  let selected : Program _ ℕ Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram :=
    projectSecond rawCodeBitEncoding N_booleanCSPCaiFuSinglePinNumericProgram
  let numeric : Program _ NumericCode Input_booleanCSPCaiFuSinglePinNumericProgram numericCodeBitEncoding :=
    Gaussian.rawCodeToNumericProgram.comp raw
  let edgeCount : Program _ ℕ Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram :=
    (projectFirst N_booleanCSPCaiFuSinglePinNumericProgram Sides).comp numeric
  let sides : Program _ (List NumericRow × List NumericRow) Input_booleanCSPCaiFuSinglePinNumericProgram
      Sides :=
    (projectSecond N_booleanCSPCaiFuSinglePinNumericProgram Sides).comp numeric
  let left : Program _ (List NumericRow) Input_booleanCSPCaiFuSinglePinNumericProgram LR :=
    (projectFirst LR LR).comp sides
  let right : Program _ (List NumericRow) Input_booleanCSPCaiFuSinglePinNumericProgram LR :=
    (projectSecond LR LR).comp sides
  let one : Program _ ℕ Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram := constant Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram 1
  let newCount : Program _ ℕ Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram :=
    add.comp (edgeCount.fanout one)
  let newLeft : Program _ (List NumericRow) Input_booleanCSPCaiFuSinglePinNumericProgram LR :=
    caiFuSinglePinLeftRowsProgram.comp
      ((edgeCount.fanout selected).fanout left)
  let label : Program _ ℕ Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram :=
    constant Input_booleanCSPCaiFuSinglePinNumericProgram N_booleanCSPCaiFuSinglePinNumericProgram pinLabel
  let freshPorts : Program _ (List ℕ) Input_booleanCSPCaiFuSinglePinNumericProgram LN_booleanCSPCaiFuSinglePinNumericProgram :=
    (singletonFramedList N_booleanCSPCaiFuSinglePinNumericProgram).comp edgeCount
  let freshRow : Program _ NumericRow Input_booleanCSPCaiFuSinglePinNumericProgram R_booleanCSPCaiFuSinglePinNumericProgram :=
    label.fanout freshPorts
  let newRight : Program _ (List NumericRow) Input_booleanCSPCaiFuSinglePinNumericProgram LR :=
    (appendFramedList R_booleanCSPCaiFuSinglePinNumericProgram).comp
      (right.fanout ((singletonFramedList R_booleanCSPCaiFuSinglePinNumericProgram).comp freshRow))
  exact newCount.fanout (newLeft.fanout newRight)

/-- The single pin numeric program adds one edge and the pin row. -/
@[simp] theorem caiFuSinglePinNumericProgram_run
    (pinLabel : ℕ) (base : RawCode) (selected : ℕ) :
    (caiFuSinglePinNumericProgram pinLabel).run (base, selected) =
      (base.edgeCount + 1,
        (caiFuSinglePinLeftRowsProgram.run
          ((base.edgeCount, selected),
            base.left.map Row.toNumeric),
          base.right.map Row.toNumeric ++
            [(pinLabel, [base.edgeCount])])) := by
  simp [caiFuSinglePinNumericProgram, RawCode.toNumeric]

end SymPlGH.Bridge
