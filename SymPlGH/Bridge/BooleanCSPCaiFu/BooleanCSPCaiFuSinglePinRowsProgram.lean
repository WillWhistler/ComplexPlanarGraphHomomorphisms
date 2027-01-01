module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSinglePinMapTablesProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Paid ordered row insertion for one forced-one pin

The input has the edge count, selected physical left-row index and
complete numeric left rows. A standard TM2 lookup reads the selected
row, appends the fresh edge at its final port, and a second indexed
machine replaces exactly that row. All other row bytes keep their
original order, and an out-of-range selection is total.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuSinglePinRowsProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuSinglePinRowsProgram := listBitEncoding N_booleanCSPCaiFuSinglePinRowsProgram
abbrev R_booleanCSPCaiFuSinglePinRowsProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuSinglePinRowsProgram.LR := listBitEncoding R_booleanCSPCaiFuSinglePinRowsProgram
open BooleanCSPCaiFuSinglePinRowsProgram
abbrev Input_booleanCSPCaiFuSinglePinRowsProgram := prodBitEncoding (prodBitEncoding N_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram) LR

/-- Print one selected row with its final fresh port appended. -/
noncomputable def caiFuSinglePinLeftRowsProgram :
    Program ((ℕ × ℕ) × List NumericRow) (List NumericRow)
      Input_booleanCSPCaiFuSinglePinRowsProgram LR := by
  let context : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuSinglePinRowsProgram (prodBitEncoding N_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram) :=
    projectFirst (prodBitEncoding N_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram) LR
  let rows : Program _ (List NumericRow) Input_booleanCSPCaiFuSinglePinRowsProgram LR :=
    projectSecond (prodBitEncoding N_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram) LR
  let edgeCount : Program _ ℕ Input_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram :=
    (projectFirst N_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram).comp context
  let selected : Program _ ℕ Input_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram :=
    (projectSecond N_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram).comp context
  let old : Program _ NumericRow Input_booleanCSPCaiFuSinglePinRowsProgram R_booleanCSPCaiFuSinglePinRowsProgram :=
    (selectFramedListGetD R_booleanCSPCaiFuSinglePinRowsProgram (0, [])).comp
      (selected.fanout rows)
  let oldLabel : Program _ ℕ Input_booleanCSPCaiFuSinglePinRowsProgram N_booleanCSPCaiFuSinglePinRowsProgram :=
    (projectFirst N_booleanCSPCaiFuSinglePinRowsProgram LN_booleanCSPCaiFuSinglePinRowsProgram).comp old
  let oldPorts : Program _ (List ℕ) Input_booleanCSPCaiFuSinglePinRowsProgram LN_booleanCSPCaiFuSinglePinRowsProgram :=
    (projectSecond N_booleanCSPCaiFuSinglePinRowsProgram LN_booleanCSPCaiFuSinglePinRowsProgram).comp old
  let fresh : Program _ (List ℕ) Input_booleanCSPCaiFuSinglePinRowsProgram LN_booleanCSPCaiFuSinglePinRowsProgram :=
    (singletonFramedList N_booleanCSPCaiFuSinglePinRowsProgram).comp edgeCount
  let newPorts : Program _ (List ℕ) Input_booleanCSPCaiFuSinglePinRowsProgram LN_booleanCSPCaiFuSinglePinRowsProgram :=
    (appendFramedList N_booleanCSPCaiFuSinglePinRowsProgram).comp (oldPorts.fanout fresh)
  let newRow : Program _ NumericRow Input_booleanCSPCaiFuSinglePinRowsProgram R_booleanCSPCaiFuSinglePinRowsProgram :=
    oldLabel.fanout newPorts
  exact (setFramedList R_booleanCSPCaiFuSinglePinRowsProgram).comp
    ((selected.fanout newRow).fanout rows)

/-- The single pin left rows program adds the new edge to the selected left row. -/
@[simp] theorem caiFuSinglePinLeftRowsProgram_run
    (edgeCount selected : ℕ) (rows : List NumericRow) :
    caiFuSinglePinLeftRowsProgram.run
        ((edgeCount, selected), rows) =
      rows.set selected
        ((rows[selected]?.getD (0, [])).1,
          (rows[selected]?.getD (0, [])).2 ++ [edgeCount]) := by
  simp [caiFuSinglePinLeftRowsProgram]

end SymPlGH.Bridge
