module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSinglePinNumericProgram
/-!
# One paid writer for two ordered forced-one leaves

The first numeric step starts from the public RawCode; the second
starts from the proof-free numeric output. The complete framed code
is serialized once at the end. Both selected row indices are encoded
binary naturals, and the two pin labels are fixed program parameters.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuTwoPinNumericProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuTwoPinNumericProgram := listBitEncoding N_booleanCSPCaiFuTwoPinNumericProgram
abbrev R_booleanCSPCaiFuTwoPinNumericProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuTwoPinNumericProgram.LR := listBitEncoding R_booleanCSPCaiFuTwoPinNumericProgram
open BooleanCSPCaiFuTwoPinNumericProgram
abbrev BooleanCSPCaiFuTwoPinNumericProgram.Sides := prodBitEncoding LR LR
abbrev BooleanCSPCaiFuTwoPinNumericProgram.StepInput := prodBitEncoding numericCodeBitEncoding N_booleanCSPCaiFuTwoPinNumericProgram
private abbrev Input := prodBitEncoding rawCodeBitEncoding
  (prodBitEncoding N_booleanCSPCaiFuTwoPinNumericProgram N_booleanCSPCaiFuTwoPinNumericProgram)

/-- Apply one ordered single-pin edit directly to a proof-free numeric
code. This is a standard-TM2 program on all numeric triples. -/
noncomputable def caiFuSinglePinNumericStepProgram (pinLabel : ℕ) :
    Program (NumericCode × ℕ) NumericCode StepInput
      numericCodeBitEncoding := by
  let code : Program _ NumericCode StepInput numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding N_booleanCSPCaiFuTwoPinNumericProgram
  let selected : Program _ ℕ StepInput N_booleanCSPCaiFuTwoPinNumericProgram :=
    projectSecond numericCodeBitEncoding N_booleanCSPCaiFuTwoPinNumericProgram
  let edgeCount : Program _ ℕ StepInput N_booleanCSPCaiFuTwoPinNumericProgram :=
    (projectFirst N_booleanCSPCaiFuTwoPinNumericProgram Sides).comp code
  let sides : Program _ (List NumericRow × List NumericRow)
      StepInput Sides :=
    (projectSecond N_booleanCSPCaiFuTwoPinNumericProgram Sides).comp code
  let left : Program _ (List NumericRow) StepInput LR :=
    (projectFirst LR LR).comp sides
  let right : Program _ (List NumericRow) StepInput LR :=
    (projectSecond LR LR).comp sides
  let one : Program _ ℕ StepInput N_booleanCSPCaiFuTwoPinNumericProgram := constant StepInput N_booleanCSPCaiFuTwoPinNumericProgram 1
  let newCount : Program _ ℕ StepInput N_booleanCSPCaiFuTwoPinNumericProgram :=
    add.comp (edgeCount.fanout one)
  let newLeft : Program _ (List NumericRow) StepInput LR :=
    caiFuSinglePinLeftRowsProgram.comp
      ((edgeCount.fanout selected).fanout left)
  let label : Program _ ℕ StepInput N_booleanCSPCaiFuTwoPinNumericProgram :=
    constant StepInput N_booleanCSPCaiFuTwoPinNumericProgram pinLabel
  let freshPorts : Program _ (List ℕ) StepInput LN_booleanCSPCaiFuTwoPinNumericProgram :=
    (singletonFramedList N_booleanCSPCaiFuTwoPinNumericProgram).comp edgeCount
  let freshRow : Program _ NumericRow StepInput R_booleanCSPCaiFuTwoPinNumericProgram :=
    label.fanout freshPorts
  let newRight : Program _ (List NumericRow) StepInput LR :=
    (appendFramedList R_booleanCSPCaiFuTwoPinNumericProgram).comp
      (right.fanout ((singletonFramedList R_booleanCSPCaiFuTwoPinNumericProgram).comp freshRow))
  exact newCount.fanout (newLeft.fanout newRight)

/-- One pin step adds one edge and the pin row. -/
@[simp] theorem caiFuSinglePinNumericStepProgram_run
    (pinLabel : ℕ) (code : NumericCode) (selected : ℕ) :
    (caiFuSinglePinNumericStepProgram pinLabel).run (code, selected) =
      (code.1 + 1,
        (caiFuSinglePinLeftRowsProgram.run
          ((code.1, selected), code.2.1),
          code.2.2 ++ [(pinLabel, [code.1])])) := by
  simp [caiFuSinglePinNumericStepProgram]

end SymPlGH.Bridge
