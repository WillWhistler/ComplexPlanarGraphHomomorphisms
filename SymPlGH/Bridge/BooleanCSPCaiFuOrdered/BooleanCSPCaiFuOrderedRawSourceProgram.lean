module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathPrefixCap
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# A single raw-source machine with an internally printed cap

The original certified raw code and an indexed original right-row
port interval are the only input. The machine normalizes ignored
left labels, scans the original word length and selected row degree,
prints a unary cubic cap, then runs the checked chronological chord
loop and its paid scalar-count readout.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedRawSourceProgram := natBitEncoding
abbrev BooleanCSPCaiFuOrderedRawSourceProgram.NN := prodBitEncoding N_booleanCSPCaiFuOrderedRawSourceProgram N_booleanCSPCaiFuOrderedRawSourceProgram
open BooleanCSPCaiFuOrderedRawSourceProgram
abbrev BooleanCSPCaiFuOrderedRawSourceProgram.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedRawSourceProgram NN
abbrev U_booleanCSPCaiFuOrderedRawSourceProgram := unaryNatBitEncoding
abbrev LN_booleanCSPCaiFuOrderedRawSourceProgram := listBitEncoding N_booleanCSPCaiFuOrderedRawSourceProgram
abbrev R_booleanCSPCaiFuOrderedRawSourceProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuOrderedRawSourceProgram.LR := listBitEncoding R_booleanCSPCaiFuOrderedRawSourceProgram
abbrev BooleanCSPCaiFuOrderedRawSourceProgram.Sides := prodBitEncoding LR LR
abbrev BooleanCSPCaiFuOrderedRawSourceProgram.Code := numericCodeBitEncoding

/-- Erase proofs after the paid normalization of ignored left
signature labels. -/
noncomputable def caiFuOrderedNormalizedNumericProgram
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :
    Program (CaiFuEQcRawSource right) NumericCode
      (caiFuEQcRawSourceBitEncoding right) Code :=
  Gaussian.rawCodeToNumericProgram.comp
    (caiFuEQcRawSourceLabelPrinter right)

/-- The normalised numeric program computes the numeric form of the arity-normalised input. -/
@[simp] theorem caiFuOrderedNormalizedNumericProgram_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    (caiFuOrderedNormalizedNumericProgram right).run input =
      (input.arityNormalized right).val.toNumeric := by
  simp [caiFuOrderedNormalizedNumericProgram,
    CaiFuEQcRawSource.arityNormalized]

/-- Count the selected original right row's physically framed ports,
returning the degree in unary. -/
noncomputable def caiFuOrderedSelectedDegreeProgram
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :
    Program
      (CaiFuEQcRawSource right × (ℕ × (ℕ × ℕ)))
      ℕ
      (prodBitEncoding (caiFuEQcRawSourceBitEncoding right) NNN)
      U_booleanCSPCaiFuOrderedRawSourceProgram := by
  let Src := caiFuEQcRawSourceBitEncoding right
  let Input := prodBitEncoding Src NNN
  let source : Program _ (CaiFuEQcRawSource right) Input Src :=
    projectFirst Src NNN
  let indices : Program _ (ℕ × (ℕ × ℕ)) Input NNN :=
    projectSecond Src NNN
  let selected : Program _ ℕ Input N_booleanCSPCaiFuOrderedRawSourceProgram :=
    (projectFirst N_booleanCSPCaiFuOrderedRawSourceProgram NN).comp indices
  let normalized : Program _ NumericCode Input Code :=
    (caiFuOrderedNormalizedNumericProgram right).comp source
  let sides : Program _ (List NumericRow × List NumericRow) Input
      Sides := (projectSecond N_booleanCSPCaiFuOrderedRawSourceProgram Sides).comp normalized
  let rightRows : Program _ (List NumericRow) Input LR :=
    (projectSecond LR LR).comp sides
  let chosen : Program _ NumericRow Input R_booleanCSPCaiFuOrderedRawSourceProgram :=
    (selectFramedListGetD R_booleanCSPCaiFuOrderedRawSourceProgram (0, [])).comp
      (selected.fanout rightRows)
  let ports : Program _ (List ℕ) Input LN_booleanCSPCaiFuOrderedRawSourceProgram :=
    (projectSecond N_booleanCSPCaiFuOrderedRawSourceProgram LN_booleanCSPCaiFuOrderedRawSourceProgram).comp chosen
  exact (framedListLengthUnary N_booleanCSPCaiFuOrderedRawSourceProgram).comp ports

/-- The selected degree program computes the degree of the selected vertex. -/
@[simp] theorem caiFuOrderedSelectedDegreeProgram_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (selected start steps : ℕ) :
    (caiFuOrderedSelectedDegreeProgram right).run
      (input, (selected, (start, steps))) =
      (((input.arityNormalized right).val.toNumeric).2.2[selected]?.getD
        (0, [])).2.length := by
  simp only [caiFuOrderedSelectedDegreeProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, framedListLengthUnary_run,
    caiFuOrderedNormalizedNumericProgram_run]

/-- Print the cubic cap in unary from the original physical source
word and the selected normalized right-row degree. -/
noncomputable def caiFuOrderedSourceCapProgram
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :
    Program
      (CaiFuEQcRawSource right × (ℕ × (ℕ × ℕ)))
      ℕ
      (prodBitEncoding (caiFuEQcRawSourceBitEncoding right) NNN)
      U_booleanCSPCaiFuOrderedRawSourceProgram := by
  let Src := caiFuEQcRawSourceBitEncoding right
  let Input := prodBitEncoding Src NNN
  let source : Program _ (CaiFuEQcRawSource right) Input Src :=
    projectFirst Src NNN
  let degree := caiFuOrderedSelectedDegreeProgram right
  let sourceBits : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram :=
    (physicalEncodingSizeUnary Src).comp source
  let rightCount : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram :=
    constant Input U_booleanCSPCaiFuOrderedRawSourceProgram right.length
  let four : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram := constant Input U_booleanCSPCaiFuOrderedRawSourceProgram 4
  let two : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram := constant Input U_booleanCSPCaiFuOrderedRawSourceProgram 2
  let twoFiveSix : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram := constant Input U_booleanCSPCaiFuOrderedRawSourceProgram 256
  let fourDegree : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram :=
    mulUnary.comp (four.fanout degree)
  let base : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram :=
    addUnary.comp
      ((addUnary.comp
        ((addUnary.comp (sourceBits.fanout rightCount)).fanout
          fourDegree)).fanout two)
  let cap : Program _ ℕ Input U_booleanCSPCaiFuOrderedRawSourceProgram :=
    mulUnary.comp (twoFiveSix.fanout ((powerUnary 3).comp base))
  exact cap

/-- The source cap program computes the size cap from the encoding size. -/
@[simp] theorem caiFuOrderedSourceCapProgram_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (selected start steps : ℕ) :
    (caiFuOrderedSourceCapProgram right).run
      (input, (selected, (start, steps))) =
      256 * (rawCodeBitEncoding.size input.val + right.length +
        4 * (((input.arityNormalized right).val.toNumeric).2.2[selected]?.getD
          (0, [])).2.length + 2) ^ 3 := by
  have hsourceSize :
      (caiFuEQcRawSourceBitEncoding right).size input =
      rawCodeBitEncoding.size input.val := rfl
  simp only [caiFuOrderedSourceCapProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run,
    physicalEncodingSizeUnary_run,
    caiFuOrderedSelectedDegreeProgram_run,
    constant_run, addUnary_run, mulUnary_run,
    powerUnary_run, hsourceSize]

/-- One standard-TM2 compiler from the certified raw source and
ordinary binary row/port indices. All extra working space is printed
in unary from the source word and selected row degree. -/
noncomputable def caiFuOrderedRawSourceWithCountProgram
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (binaryLabel : ℕ) :
    Program
      (CaiFuEQcRawSource right × (ℕ × (ℕ × ℕ)))
      (NumericCode × ℕ)
      (prodBitEncoding (caiFuEQcRawSourceBitEncoding right) NNN)
      (prodBitEncoding Code N_booleanCSPCaiFuOrderedRawSourceProgram) := by
  let Src := caiFuEQcRawSourceBitEncoding right
  let Input := prodBitEncoding Src NNN
  let source : Program _ (CaiFuEQcRawSource right) Input Src :=
    projectFirst Src NNN
  let indices : Program _ (ℕ × (ℕ × ℕ)) Input NNN :=
    projectSecond Src NNN
  let normalized : Program _ NumericCode Input Code :=
    (caiFuOrderedNormalizedNumericProgram right).comp source
  let cap := caiFuOrderedSourceCapProgram right
  let payload : Program _ ((ℕ × NumericCode) × (ℕ × (ℕ × ℕ)))
      Input (prodBitEncoding (prodBitEncoding U_booleanCSPCaiFuOrderedRawSourceProgram Code) NNN) :=
    (cap.fanout normalized).fanout indices
  exact (caiFuOrderedPathCappedWithCountProgram binaryLabel).comp
    payload

/-- The raw source program computes the capped path together with its row count. -/
theorem caiFuOrderedRawSourceWithCountProgram_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (binaryLabel : ℕ)
    (input : CaiFuEQcRawSource right)
    (selected start steps : ℕ) :
    (caiFuOrderedRawSourceWithCountProgram right binaryLabel).run
      (input, (selected, (start, steps))) =
    (caiFuOrderedPathCappedWithCountProgram binaryLabel).run
      (((caiFuOrderedSourceCapProgram right).run
          (input, (selected, (start, steps))),
        (caiFuOrderedNormalizedNumericProgram right).run input),
        (selected, (start, steps))) := by
  rfl

private theorem cai_fu_numeric_selected_right_degree
    (code : RawCode) (selected : Fin code.right.length) :
    ((code.toNumeric).2.2[selected.val]?.getD (0, [])).2.length =
      (code.right.get selected).ports.length := by
  simp [RawCode.toNumeric, Row.toNumeric]

set_option maxHeartbeats 500000 in
/-- At a selected right row of the arity-normalised code, the ordered raw source program runs the
    capped ordered path program on the source cap of that row and the numeric code. -/
theorem caiFuOrderedRawSourceWithCountProgram_selectedRun
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (binaryLabel : ℕ)
    (input : CaiFuEQcRawSource right)
    (selected : Fin (input.arityNormalized right).val.right.length)
    (start steps : ℕ) :
    (caiFuOrderedRawSourceWithCountProgram right binaryLabel).run
      (input, (selected.val, (start, steps))) =
    (caiFuOrderedPathCappedWithCountProgram binaryLabel).run
      ((caiFuOrderedSourceCap input selected,
        (input.arityNormalized right).val.toNumeric),
        (selected.val, (start, steps))) := by
  have hget :
      (((input.arityNormalized right).val.toNumeric).2.2[selected.val]?.getD
          (0, [])).2.length =
        ((input.arityNormalized right).val.right.get selected).ports.length :=
    cai_fu_numeric_selected_right_degree (input.arityNormalized right).val
      selected
  rw [caiFuOrderedRawSourceWithCountProgram_run]
  rw [caiFuOrderedSourceCapProgram_run,
    caiFuOrderedNormalizedNumericProgram_run]
  congr 1
  simp only [caiFuOrderedSourceCap, hget]

/-- The internally paid cap makes the raw-source machine agree with
the complete certified physical ordered path, without an auxiliary
cap or prefix-size premise in the public input. -/
theorem caiFuOrderedRawSourceWithCountProgram_physical
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (selected : Fin (input.arityNormalized right).val.right.length)
    (start steps : ℕ)
    (hbound : start + steps <
      ((input.arityNormalized right).val.right.get selected).ports.length)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    (caiFuOrderedRawSourceWithCountProgram right binaryLabel.val).run
      (input, (selected.val, (start, steps))) =
      let original := input.arityNormalized right
      let pairs := caiFuOriginalAdjacentRightPath original.val
        selected start steps hbound
      let final := caiFuOrderedPhysicalPath right original scalar
        binaryLabel htable pairs
      (final.1.val.toNumeric,
        caiFuOriginalAdjacentChordCount original pairs) := by
  rw [caiFuOrderedRawSourceWithCountProgram_selectedRun]
  exact caiFuOrderedPathCappedWithCountProgram_physical
    right (input.arityNormalized right) selected start steps hbound
    scalar binaryLabel htable (caiFuOrderedSourceCap input selected)
    (caiFuOrderedSourceCap_prefixFits right input selected start steps
      hbound scalar binaryLabel htable)

end SymPlGH.Bridge
