module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedNumericChord

/-!
# Numeric incidence lookup in the threaded chord writer

The control lookup reads the current numeric right row and resolves
its two edge IDs against the current numeric left occurrence table.
It retains the cyclic predecessor of the first left port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedNumericControls := natBitEncoding
abbrev NN_booleanCSPCaiFuOrderedNumericControls := prodBitEncoding N_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls
abbrev BooleanCSPCaiFuOrderedNumericControls.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls
open BooleanCSPCaiFuOrderedNumericControls
abbrev R_booleanCSPCaiFuOrderedNumericControls := numericRowBitEncoding
abbrev BooleanCSPCaiFuOrderedNumericControls.LR := listBitEncoding R_booleanCSPCaiFuOrderedNumericControls
abbrev LN_booleanCSPCaiFuOrderedNumericControls := listBitEncoding N_booleanCSPCaiFuOrderedNumericControls
abbrev BooleanCSPCaiFuOrderedNumericControls.Sides := prodBitEncoding LR LR
abbrev Input_booleanCSPCaiFuOrderedNumericControls := prodBitEncoding numericCodeBitEncoding NNN

/-- The numeric version of the source-paid adjacent control
reader. The current code can be a previous chord output. -/
noncomputable def caiFuNumericAdjacentControlsProgram :
    Program (NumericCode × (ℕ × (ℕ × ℕ)))
      PairChordRowControls Input_booleanCSPCaiFuOrderedNumericControls pairChordRowControlsBitEncoding := by
  let code : Program _ NumericCode Input_booleanCSPCaiFuOrderedNumericControls numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding NNN
  let indices : Program _ (ℕ × (ℕ × ℕ)) Input_booleanCSPCaiFuOrderedNumericControls NNN :=
    projectSecond numericCodeBitEncoding NNN
  let rowIndex : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls).comp indices
  let ports : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls).comp indices
  let firstPort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls).comp ports
  let secondPort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls).comp ports
  let sides : Program _ (List NumericRow × List NumericRow)
      Input_booleanCSPCaiFuOrderedNumericControls Sides := (projectSecond N_booleanCSPCaiFuOrderedNumericControls Sides).comp code
  let left : Program _ (List NumericRow) Input_booleanCSPCaiFuOrderedNumericControls LR :=
    (projectFirst LR LR).comp sides
  let right : Program _ (List NumericRow) Input_booleanCSPCaiFuOrderedNumericControls LR :=
    (projectSecond LR LR).comp sides
  let chosen : Program _ NumericRow Input_booleanCSPCaiFuOrderedNumericControls R_booleanCSPCaiFuOrderedNumericControls :=
    (selectFramedListGetD R_booleanCSPCaiFuOrderedNumericControls (0, [])).comp (rowIndex.fanout right)
  let chosenPorts : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedNumericControls LN_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls LN_booleanCSPCaiFuOrderedNumericControls).comp chosen
  let firstEdge : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (selectFramedListGetD N_booleanCSPCaiFuOrderedNumericControls 0).comp (firstPort.fanout chosenPorts)
  let secondEdge : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (selectFramedListGetD N_booleanCSPCaiFuOrderedNumericControls 0).comp (secondPort.fanout chosenPorts)
  let table : Program _ (List NumericPortRecord) Input_booleanCSPCaiFuOrderedNumericControls
      (listBitEncoding (prodBitEncoding N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls)) :=
    numericPortTableProgram.comp left
  let firstRecord : Program _ NumericPortRecord Input_booleanCSPCaiFuOrderedNumericControls
      (prodBitEncoding N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls) :=
    numericPortLookupProgram.comp (firstEdge.fanout table)
  let secondRecord : Program _ NumericPortRecord Input_booleanCSPCaiFuOrderedNumericControls
      (prodBitEncoding N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls) :=
    numericPortLookupProgram.comp (secondEdge.fanout table)
  let firstSite : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls).comp firstRecord
  let secondSite : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls NN_booleanCSPCaiFuOrderedNumericControls).comp secondRecord
  let firstRow : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls).comp firstSite
  let firstSitePort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls).comp firstSite
  let leftRow : Program _ NumericRow Input_booleanCSPCaiFuOrderedNumericControls R_booleanCSPCaiFuOrderedNumericControls :=
    (selectFramedListGetD R_booleanCSPCaiFuOrderedNumericControls (0, [])).comp (firstRow.fanout left)
  let leftPorts : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedNumericControls LN_booleanCSPCaiFuOrderedNumericControls :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericControls LN_booleanCSPCaiFuOrderedNumericControls).comp leftRow
  let leftArity : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (lengthFramedList N_booleanCSPCaiFuOrderedNumericControls).comp leftPorts
  let zero : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls := constant Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls 0
  let isFirst : Program _ Bool Input_booleanCSPCaiFuOrderedNumericControls boolBitEncoding :=
    equal.comp (firstSitePort.fanout zero)
  let lastPort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    subtractSucc.comp (leftArity.fanout zero)
  let previousPort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    subtractSucc.comp (firstSitePort.fanout zero)
  let predecessor : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericControls N_booleanCSPCaiFuOrderedNumericControls :=
    (selectByBool N_booleanCSPCaiFuOrderedNumericControls).comp
      (isFirst.fanout (lastPort.fanout previousPort))
  exact firstRow.fanout (predecessor.fanout secondSite)

/-- The numeric adjacent controls program computes the controls of two adjacent ports of a row. -/
@[simp] theorem caiFuNumericAdjacentControlsProgram_run
    (code : NumericCode) (row first second : ℕ) :
    caiFuNumericAdjacentControlsProgram.run
      (code, (row, (first, second))) =
      let chosen := code.2.2[row]?.getD (0, [])
      let firstEdge := chosen.2[first]?.getD 0
      let secondEdge := chosen.2[second]?.getD 0
      let firstSite := (numericPortLookup firstEdge
        (numericPortTable code.2.1)).2
      let secondSite := (numericPortLookup secondEdge
        (numericPortTable code.2.1)).2
      let arity := (code.2.1[firstSite.1]?.getD (0, [])).2.length
      (firstSite.1,
        (if firstSite.2 = 0 then arity - 1 else firstSite.2 - 1,
          (secondSite.1, secondSite.2))) := by
  simp [caiFuNumericAdjacentControlsProgram,
    numericPortTableProgram_run, numericPortLookupProgram_run]

/-- Exact compatibility with the preexisting RawCode control reader,
which is the local proof of site correctness for each physical step. -/
theorem caiFuNumericAdjacentControlsProgram_toNumeric
    (base : RawCode) (row first second : ℕ) :
    caiFuNumericAdjacentControlsProgram.run
      (base.toNumeric, (row, (first, second))) =
      caiFuAdjacentPairChordControlsProgram.run
        (base, (row, (first, second))) := by
  simp [caiFuNumericAdjacentControlsProgram_run,
    caiFuAdjacentPairChordControlsProgram_run, RawCode.toNumeric]

end SymPlGH.Bridge
