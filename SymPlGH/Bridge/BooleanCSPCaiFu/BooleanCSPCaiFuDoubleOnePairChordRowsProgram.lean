module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordFramedEditProgram
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# Paid labelled row insertion for the binary parity pair chord

This writer edits the complete numeric left rows, retaining every
old label. It inserts one fresh edge immediately after each of two
named existing ports in distinct rows. The raw-code and right-row
assembly use this bounded, costed component.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuDoubleOnePairChordRowsProgram := natBitEncoding
abbrev L_booleanCSPCaiFuDoubleOnePairChordRowsProgram := listBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram
abbrev R_booleanCSPCaiFuDoubleOnePairChordRowsProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuDoubleOnePairChordRowsProgram.LR := listBitEncoding R_booleanCSPCaiFuDoubleOnePairChordRowsProgram
open BooleanCSPCaiFuDoubleOnePairChordRowsProgram
abbrev Input_booleanCSPCaiFuDoubleOnePairChordRowsProgram := prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram
  (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR))

/-- Standard-TM2 insertion of a new edge ID in one labelled numeric
left row after a named old port. -/
noncomputable def caiFuPairChordNumericRowInsertProgram :
    Program (ℕ × (ℕ × (ℕ × List NumericRow)))
      (List NumericRow) Input_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR := by
  let I := Input_booleanCSPCaiFuDoubleOnePairChordRowsProgram
  let rest₁ : Program _ (ℕ × (ℕ × List NumericRow)) I
      (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR)) :=
    projectSecond N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR))
  let rest₂ : Program _ (ℕ × List NumericRow) I
      (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR) :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR)).comp rest₁
  let rowIndex : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordRowsProgram :=
    projectFirst N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR))
  let portIndex : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordRowsProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR)).comp rest₁
  let newId : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordRowsProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR).comp rest₂
  let rows : Program _ (List NumericRow) I LR :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordRowsProgram LR).comp rest₂
  let old : Program _ NumericRow I R_booleanCSPCaiFuDoubleOnePairChordRowsProgram :=
    (selectFramedListGetD R_booleanCSPCaiFuDoubleOnePairChordRowsProgram (0, [])).comp (rowIndex.fanout rows)
  let label : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordRowsProgram := (projectFirst N_booleanCSPCaiFuDoubleOnePairChordRowsProgram L_booleanCSPCaiFuDoubleOnePairChordRowsProgram).comp old
  let ports : Program _ (List ℕ) I L_booleanCSPCaiFuDoubleOnePairChordRowsProgram := (projectSecond N_booleanCSPCaiFuDoubleOnePairChordRowsProgram L_booleanCSPCaiFuDoubleOnePairChordRowsProgram).comp old
  let newPorts : Program _ (List ℕ) I L_booleanCSPCaiFuDoubleOnePairChordRowsProgram :=
    (framedInsertAtProgram N_booleanCSPCaiFuDoubleOnePairChordRowsProgram).comp
      ((successor.comp portIndex).fanout (newId.fanout ports))
  let newRow : Program _ NumericRow I R_booleanCSPCaiFuDoubleOnePairChordRowsProgram := label.fanout newPorts
  exact (framedReplaceAtProgram R_booleanCSPCaiFuDoubleOnePairChordRowsProgram).comp
    (rowIndex.fanout (newRow.fanout rows))

/-- The row insertion program inserts the new port identifier into row `rowIndex` just after
    position `portIndex`. -/
@[simp] theorem caiFuPairChordNumericRowInsertProgram_run
    (rowIndex portIndex newId : ℕ)
    (rows : List NumericRow) :
    caiFuPairChordNumericRowInsertProgram.run
      (rowIndex, (portIndex, (newId, rows))) =
    rows.take rowIndex ++
      [((rows[rowIndex]?.getD (0, [])).1,
        (rows[rowIndex]?.getD (0, [])).2.take (portIndex + 1) ++
          [newId] ++
          (rows[rowIndex]?.getD (0, [])).2.drop (portIndex + 1))] ++
      rows.drop (rowIndex + 1) := by
  simp [caiFuPairChordNumericRowInsertProgram]

/-- For an existing row and port, the paid writer is exactly a
label-preserving `set` with ordered `insertIdx`. -/
theorem caiFuPairChordNumericRowInsertProgram_exact
    (rowIndex portIndex newId : ℕ)
    (rows : List NumericRow)
    (hrow : rowIndex < rows.length)
    (hport : portIndex < (rows[rowIndex]).2.length) :
    caiFuPairChordNumericRowInsertProgram.run
      (rowIndex, (portIndex, (newId, rows))) =
    rows.set rowIndex
      ((rows[rowIndex]).1,
        (rows[rowIndex]).2.insertIdx (portIndex + 1) newId) := by
  rw [caiFuPairChordNumericRowInsertProgram_run]
  rw [List.getElem?_eq_getElem hrow]
  simp only [Option.getD_some]
  have hinsert := framedInsertAtProgram_exact N_booleanCSPCaiFuDoubleOnePairChordRowsProgram
    (portIndex + 1) newId (rows[rowIndex]).2 (by omega)
  rw [framedInsertAtProgram_run] at hinsert
  rw [hinsert]
  simpa [List.append_assoc] using
    (List.set_eq_take_cons_drop
      ((rows[rowIndex]).1,
        (rows[rowIndex]).2.insertIdx (portIndex + 1) newId)
      hrow).symm

end SymPlGH.Bridge
