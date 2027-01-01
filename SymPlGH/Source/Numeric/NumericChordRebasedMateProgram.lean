module

public import SymPlGH.Source.Numeric.NumericChordCutProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Algorithm.Pfaffian.NumericOrbitScanBridge

/-!
# Rebase a printed mate table at one vertex

To read a mate in the cut, take its position back to the original
row, look up the old mate, then put that mate in the cut. The indexed
row host repeats this once per position of the supplied row.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericChordRebasedMateProgram := natBitEncoding
abbrev NumericChordRebasedMateProgram.LN := listBitEncoding N_numericChordRebasedMateProgram
open NumericChordRebasedMateProgram
abbrev NumericChordRebasedMateProgram.NN := prodBitEncoding N_numericChordRebasedMateProgram N_numericChordRebasedMateProgram
abbrev NumericChordRebasedMateProgram.RequestBits := prodBitEncoding LN NN
abbrev RowAndCutBits := prodBitEncoding LN N_numericChordRebasedMateProgram

/-- Look up one mate after a change of cyclic cut on the printed row. -/
noncomputable def numericChordMateInCutProgram :
    Program (List ℕ × (ℕ × ℕ)) ℕ RequestBits N_numericChordRebasedMateProgram := by
  let row := projectFirst LN NN
  let request := projectSecond LN NN
  let width := (lengthFramedList N_numericChordRebasedMateProgram).comp row
  let cut := (projectFirst N_numericChordRebasedMateProgram N_numericChordRebasedMateProgram).comp request
  let oldIndex := numericPortFromCutProgram.comp (width.fanout request)
  let oldMate := (selectFramedListGetD N_numericChordRebasedMateProgram 0).comp (oldIndex.fanout row)
  exact numericPortIntoCutProgram.comp (width.fanout (cut.fanout oldMate))

noncomputable def rebaseMateRowCellProgram :
    Program ((List ℕ × ℕ) × (ℕ × ℕ)) ℕ (prodBitEncoding RowAndCutBits NN) N_numericChordRebasedMateProgram := by
  let retained := projectFirst RowAndCutBits NN
  let slot := (projectFirst N_numericChordRebasedMateProgram N_numericChordRebasedMateProgram).comp (projectSecond RowAndCutBits NN)
  let row := (projectFirst LN N_numericChordRebasedMateProgram).comp retained
  let cut := (projectSecond LN N_numericChordRebasedMateProgram).comp retained
  exact numericChordMateInCutProgram.comp (row.fanout (cut.fanout slot))

@[simp] theorem rebaseMateRowCellProgram_run (row : List ℕ) (cut index ignored : ℕ) :
    rebaseMateRowCellProgram.run ((row,cut),(index,ignored)) =
      numericChordMateInCutProgram.run (row,(cut,index)) := rfl

/-- Print the whole mate row in the chosen cyclic cut. -/
noncomputable def numericChordRebaseMateRowProgram :
    Program (List ℕ × ℕ) (List ℕ) RowAndCutBits LN :=
  (indexedRetainedWordRow rebaseMateRowCellProgram).comp
    ((Program.identity RowAndCutBits).fanout (projectFirst LN N_numericChordRebasedMateProgram))

end SymPlGH.Source
