module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllPairPrefixCap
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Natural

/-!
# Paid adjacent-sector list across every named right occurrence

A fixed even input mask determines finitely many adjacent sectors in
one right signature. This program scans every physically framed right
row, selects occurrences of one fixed label, and emits those sectors
in original row order. The selected positions are fixed when the
program is constructed; no binary size parameter controls output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram := listBitEncoding N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
abbrev R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram.LR := listBitEncoding R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
open BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
abbrev BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram.IndexedRow := prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
abbrev Entry_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram := prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram (prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram)
abbrev BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram.LEntry := listBitEncoding Entry_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
abbrev BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram.Code := numericCodeBitEncoding
abbrev BooleanCSPCaiFuOrderedAllOccurrenceEntriesProgram.Sides := prodBitEncoding LR LR

/-- One selected original row and fixed adjacent edge index. -/
noncomputable def caiFuOrderedNamedSectorEntryProgram :
    Program ((ℕ × NumericRow) × ℕ) (ℕ × (ℕ × ℕ))
      (prodBitEncoding IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram) Entry_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram := by
  let host : Program _ (ℕ × NumericRow)
      (prodBitEncoding IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram) IndexedRow :=
    projectFirst IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
  let edge : Program _ ℕ (prodBitEncoding IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram) N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram :=
    projectSecond IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
  let rowIndex : Program _ ℕ (prodBitEncoding IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram) N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram :=
    (projectFirst N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram).comp host
  exact rowIndex.fanout (edge.fanout (successor.comp edge))

/-- The sector entry program pairs the row index with the edge and its successor. -/
@[simp] theorem caiFuOrderedNamedSectorEntryProgram_run
    (rowIndex : ℕ) (row : NumericRow) (edge : ℕ) :
    caiFuOrderedNamedSectorEntryProgram.run
      ((rowIndex, row), edge) =
      (rowIndex, (edge, edge + 1)) := by
  simp [caiFuOrderedNamedSectorEntryProgram]

/-- For one indexed physical right row, print all fixed selected
sectors if and only if its original palette label matches. -/
noncomputable def caiFuOrderedNamedRowSectorsProgram
    (targetLabel : ℕ) (selectedEdges : List ℕ) :
    Program (ℕ × NumericRow) (List (ℕ × (ℕ × ℕ)))
      IndexedRow LEntry := by
  let host : Program _ NumericRow IndexedRow R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram :=
    projectSecond N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram
  let label : Program _ ℕ IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram :=
    (projectFirst N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram LN_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram).comp host
  let target : Program _ ℕ IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram :=
    constant IndexedRow N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram targetLabel
  let chosen : Program _ Bool IndexedRow boolBitEncoding :=
    equal.comp (label.fanout target)
  let edges : Program _ (List ℕ) IndexedRow LN_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram :=
    constant IndexedRow LN_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram selectedEdges
  let printed : Program _ (List (ℕ × (ℕ × ℕ)))
      IndexedRow LEntry :=
    (retainedWordRow caiFuOrderedNamedSectorEntryProgram).comp
      ((Program.identity IndexedRow).fanout edges)
  let empty : Program _ (List (ℕ × (ℕ × ℕ))) IndexedRow LEntry :=
    constant IndexedRow LEntry []
  exact (selectByBool LEntry).comp
    (chosen.fanout (printed.fanout empty))

/-- The row sectors program lists the sector entries of a row with the target label. -/
@[simp] theorem caiFuOrderedNamedRowSectorsProgram_run
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (rowIndex : ℕ) (row : NumericRow) :
    (caiFuOrderedNamedRowSectorsProgram targetLabel selectedEdges).run
      (rowIndex, row) =
      if row.1 = targetLabel then
        selectedEdges.map (fun edge => (rowIndex, (edge, edge + 1)))
      else [] := by
  simp [caiFuOrderedNamedRowSectorsProgram]

/-- One standard-TM2 scan of the complete framed right-row list.
All selected occurrences are visited in original indexed order. -/
noncomputable def caiFuOrderedAllOccurrenceEntriesProgram
    (targetLabel : ℕ) (selectedEdges : List ℕ) :
    Program (List NumericRow) (List (ℕ × (ℕ × ℕ))) LR LEntry :=
  (flattenFramedList Entry_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram).comp
    ((mapFramedList
      (caiFuOrderedNamedRowSectorsProgram targetLabel selectedEdges)).comp
      (enumerateFramedList R_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram))

/-- The entries program lists the sector entries of all rows with the target label. -/
@[simp] theorem caiFuOrderedAllOccurrenceEntriesProgram_run
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (rows : List NumericRow) :
    (caiFuOrderedAllOccurrenceEntriesProgram targetLabel selectedEdges).run
      rows =
      (rows.mapIdx fun rowIndex row =>
        if row.1 = targetLabel then
          selectedEdges.map (fun edge => (rowIndex, (edge, edge + 1)))
        else []).flatten := by
  simp [caiFuOrderedAllOccurrenceEntriesProgram,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  simp

/-- The public complete numeric code pays for the occurrence scan;
only its original right rows are read. -/
noncomputable def caiFuOrderedAllOccurrenceCodeEntriesProgram
    (targetLabel : ℕ) (selectedEdges : List ℕ) :
    Program NumericCode (List (ℕ × (ℕ × ℕ))) Code LEntry :=
  (caiFuOrderedAllOccurrenceEntriesProgram targetLabel selectedEdges).comp
    ((projectSecond LR LR).comp (projectSecond N_booleanCSPCaiFuOrderedAllOccurrenceEntriesProgram Sides))

/-- The code entries program lists the sector entries of all right rows of the code with the target
    label. -/
@[simp] theorem caiFuOrderedAllOccurrenceCodeEntriesProgram_run
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (code : NumericCode) :
    (caiFuOrderedAllOccurrenceCodeEntriesProgram
      targetLabel selectedEdges).run code =
      (code.2.2.mapIdx fun rowIndex row =>
        if row.1 = targetLabel then
          selectedEdges.map (fun edge => (rowIndex, (edge, edge + 1)))
        else []).flatten := by
  simp [caiFuOrderedAllOccurrenceCodeEntriesProgram]

end SymPlGH.Bridge
