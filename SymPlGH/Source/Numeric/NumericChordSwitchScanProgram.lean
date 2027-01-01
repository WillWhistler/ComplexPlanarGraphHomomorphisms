module

public import SymPlGH.Source.Numeric.NumericChordSwitchUpdateProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Scan one supplied roster of addressed switches

Print one legality bit per address and select the address at the
first true bit. Pair that selection with the corresponding table
update. An empty selection returns the input tables.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
abbrev B_numericChordSwitchScanProgram := boolBitEncoding
abbrev NumericChordSwitchScanProgram.Tables := numericChordSwitchTablesBits
open NumericChordSwitchScanProgram
abbrev NumericChordSwitchScanProgram.Address := numericChordSwitchIndexBits
abbrev NumericChordSwitchScanProgram.Addresses := listBitEncoding Address
abbrev NumericChordSwitchScanProgram.Choice := optionBitEncoding Address

/-- The bit encoding of scan inputs: tables and a roster of addresses. -/
abbrev numericChordSwitchScanInputBits := prodBitEncoding Tables Addresses
/-- The bit encoding of scan outputs: a choice and the tables. -/
abbrev numericChordSwitchScanOutputBits := prodBitEncoding Choice Tables

noncomputable def numericChordRosterChecksProgram :
    Program (NumericChordSwitchTables × List NumericChordSwitchIndex) (List Bool)
      numericChordSwitchScanInputBits (listBitEncoding B_numericChordSwitchScanProgram) :=
  retainedWordRow numericChordSwitchCandidateProgram

/-- Use the first true legality bit to read the corresponding address. -/
noncomputable def numericFindChordSwitchProgram :
    Program (NumericChordSwitchTables × List NumericChordSwitchIndex) (Option NumericChordSwitchIndex)
      numericChordSwitchScanInputBits Choice := by
  let candidates := projectSecond Tables Addresses
  let trueBit := constant numericChordSwitchScanInputBits B_numericChordSwitchScanProgram true
  let first := (firstIndexFramedList B_numericChordSwitchScanProgram).comp (trueBit.fanout numericChordRosterChecksProgram)
  exact (selectOptionalFramedList Address).comp (first.fanout candidates)

/-- The find program returns the first candidate switch address. -/
@[simp] theorem numericFindChordSwitchProgram_run (tables : NumericChordSwitchTables)
    (addresses : List NumericChordSwitchIndex) :
    numericFindChordSwitchProgram.run (tables,addresses) =
      addresses.find? (fun address => numericChordSwitchCandidateProgram.run (tables,address)) := by
  simp only [numericFindChordSwitchProgram,numericChordRosterChecksProgram,Program.comp_run,Program.fanout_run,
    retainedWordRow_run,projectSecond_run,constant_run,firstIndexFramedList_run,selectOptionalFramedList_run,
    List.find?_eq_getElem?_findIdx,List.idxOf,List.findIdx_map,Function.comp_def,beq_true]

noncomputable def applySelectedChordSwitchProgram :
    Program (Option NumericChordSwitchIndex × NumericChordSwitchTables)
      (Option NumericChordSwitchIndex × NumericChordSwitchTables)
      numericChordSwitchScanOutputBits numericChordSwitchScanOutputBits := by
  let selected := projectFirst Choice Tables
  let tables := projectSecond Choice Tables
  let present := (optionIsSome Address).comp selected
  let address := (optionGetD Address (0,(0,((0,0),(0,0))))).comp selected
  let update := numericChordSwitchApplyProgram.comp (tables.fanout address)
  exact selected.fanout ((selectByBool Tables).comp (present.fanout (update.fanout tables)))

@[simp] theorem applySelectedChordSwitchProgram_run (selected : Option NumericChordSwitchIndex)
    (tables : NumericChordSwitchTables) :
    applySelectedChordSwitchProgram.run (selected,tables) =
      (selected,match selected with
        | none => tables
        | some address => numericChordSwitchApplyProgram.run (tables,address)) := by
  cases selected <;> simp [applySelectedChordSwitchProgram]

/-- Check the candidate roster, then use the apply-only client at the
selected address. The output contains the address and both mate views. -/
noncomputable def numericChordSwitchScanProgram :
    Program (NumericChordSwitchTables × List NumericChordSwitchIndex)
      (Option NumericChordSwitchIndex × NumericChordSwitchTables)
      numericChordSwitchScanInputBits numericChordSwitchScanOutputBits :=
  applySelectedChordSwitchProgram.comp (numericFindChordSwitchProgram.fanout (projectFirst Tables Addresses))

end SymPlGH.Source
