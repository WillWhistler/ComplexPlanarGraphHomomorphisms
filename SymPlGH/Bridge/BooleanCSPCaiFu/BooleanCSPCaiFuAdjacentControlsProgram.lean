module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPhysicalTrace
public import SymPlGH.Problem.Matching.MatchingGraphNumericPortLookup
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Paid adjacent pair-chord control lookup

The source supplies one right-row index and two ordered port indices.
The standard TM2 reads their physical edge IDs, finds each edge's
unique left row and port, and moves the first corner one cyclic port
back. No proof-side inverse incidence is executed by the machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuAdjacentControlsProgram := natBitEncoding
abbrev NN_booleanCSPCaiFuAdjacentControlsProgram := prodBitEncoding N_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram
abbrev BooleanCSPCaiFuAdjacentControlsProgram.NNN := prodBitEncoding N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram
open BooleanCSPCaiFuAdjacentControlsProgram
abbrev R_booleanCSPCaiFuAdjacentControlsProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuAdjacentControlsProgram.LR := listBitEncoding R_booleanCSPCaiFuAdjacentControlsProgram
abbrev LN_booleanCSPCaiFuAdjacentControlsProgram := listBitEncoding N_booleanCSPCaiFuAdjacentControlsProgram
abbrev BooleanCSPCaiFuAdjacentControlsProgram.Sides := prodBitEncoding LR LR
abbrev Input_booleanCSPCaiFuAdjacentControlsProgram := prodBitEncoding rawCodeBitEncoding NNN

private theorem caiFuFinRotate_symm_zero_val
    (n : ℕ) [NeZero n] :
    ((finRotate n).symm (0 : Fin n)).val = n - 1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
      have hlast : (finRotate (m + 1)).symm (0 : Fin (m + 1)) =
          Fin.last m := by
        apply (finRotate (m + 1)).symm_apply_eq.mpr
        exact finRotate_last'.symm
      simp only [hlast, Fin.val_last, Nat.add_one_sub_one]

/-- Numeric cyclic predecessor of a nonempty ordered row. -/
theorem caiFuLeftPort_predecessor_val
    {edgeCount : ℕ} (rows : List (Row edgeCount))
    (position : RowPort rows) :
    ((rotateRowPorts rows).symm position).2.val =
      if position.2.val = 0 then
        (rows.get position.1).ports.length - 1
      else position.2.val - 1 := by
  rcases position with ⟨row, port⟩
  change ((finRotate (rows.get row).ports.length).symm port).val = _
  letI : NeZero (rows.get row).ports.length := port.neZero
  by_cases hzero : port.val = 0
  · have hport : port = 0 := Fin.ext (by simpa using hzero)
    rw [hport]
    simpa using caiFuFinRotate_symm_zero_val
      (rows.get row).ports.length
  · rw [coe_finRotate_symm_of_ne_zero (Fin.ne_of_val_ne hzero)]
    simp [hzero]

/-- Total numeric lookup for the two left-row sites of one selected
right-row port pair. Malformed indices use framed-list defaults. -/
noncomputable def caiFuAdjacentPairChordControlsProgram :
    Program (RawCode × (ℕ × (ℕ × ℕ))) PairChordRowControls
      Input_booleanCSPCaiFuAdjacentControlsProgram pairChordRowControlsBitEncoding := by
  let raw : Program _ RawCode Input_booleanCSPCaiFuAdjacentControlsProgram rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding NNN
  let indices : Program _ (ℕ × (ℕ × ℕ)) Input_booleanCSPCaiFuAdjacentControlsProgram NNN :=
    projectSecond rawCodeBitEncoding NNN
  let rowIndex : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectFirst N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram).comp indices
  let ports : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram).comp indices
  let firstPort : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectFirst N_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram).comp ports
  let secondPort : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram).comp ports
  let numeric : Program _ NumericCode Input_booleanCSPCaiFuAdjacentControlsProgram numericCodeBitEncoding :=
    Gaussian.rawCodeToNumericProgram.comp raw
  let sides : Program _ (List NumericRow × List NumericRow)
      Input_booleanCSPCaiFuAdjacentControlsProgram Sides := (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram Sides).comp numeric
  let left : Program _ (List NumericRow) Input_booleanCSPCaiFuAdjacentControlsProgram LR :=
    (projectFirst LR LR).comp sides
  let right : Program _ (List NumericRow) Input_booleanCSPCaiFuAdjacentControlsProgram LR :=
    (projectSecond LR LR).comp sides
  let chosen : Program _ NumericRow Input_booleanCSPCaiFuAdjacentControlsProgram R_booleanCSPCaiFuAdjacentControlsProgram :=
    (selectFramedListGetD R_booleanCSPCaiFuAdjacentControlsProgram (0, [])).comp (rowIndex.fanout right)
  let chosenPorts : Program _ (List ℕ) Input_booleanCSPCaiFuAdjacentControlsProgram LN_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram LN_booleanCSPCaiFuAdjacentControlsProgram).comp chosen
  let firstEdge : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (selectFramedListGetD N_booleanCSPCaiFuAdjacentControlsProgram 0).comp (firstPort.fanout chosenPorts)
  let secondEdge : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (selectFramedListGetD N_booleanCSPCaiFuAdjacentControlsProgram 0).comp (secondPort.fanout chosenPorts)
  let table : Program _ (List NumericPortRecord) Input_booleanCSPCaiFuAdjacentControlsProgram
      (listBitEncoding (prodBitEncoding N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram)) :=
    numericPortTableProgram.comp left
  let firstRecord : Program _ NumericPortRecord Input_booleanCSPCaiFuAdjacentControlsProgram
      (prodBitEncoding N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram) :=
    numericPortLookupProgram.comp (firstEdge.fanout table)
  let secondRecord : Program _ NumericPortRecord Input_booleanCSPCaiFuAdjacentControlsProgram
      (prodBitEncoding N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram) :=
    numericPortLookupProgram.comp (secondEdge.fanout table)
  let firstSite : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram).comp firstRecord
  let secondSite : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram NN_booleanCSPCaiFuAdjacentControlsProgram).comp secondRecord
  let firstRow : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectFirst N_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram).comp firstSite
  let firstSitePort : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram).comp firstSite
  let leftRow : Program _ NumericRow Input_booleanCSPCaiFuAdjacentControlsProgram R_booleanCSPCaiFuAdjacentControlsProgram :=
    (selectFramedListGetD R_booleanCSPCaiFuAdjacentControlsProgram (0, [])).comp (firstRow.fanout left)
  let leftPorts : Program _ (List ℕ) Input_booleanCSPCaiFuAdjacentControlsProgram LN_booleanCSPCaiFuAdjacentControlsProgram :=
    (projectSecond N_booleanCSPCaiFuAdjacentControlsProgram LN_booleanCSPCaiFuAdjacentControlsProgram).comp leftRow
  let leftArity : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (lengthFramedList N_booleanCSPCaiFuAdjacentControlsProgram).comp leftPorts
  let zero : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram := constant Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram 0
  let isFirst : Program _ Bool Input_booleanCSPCaiFuAdjacentControlsProgram boolBitEncoding :=
    equal.comp (firstSitePort.fanout zero)
  let lastPort : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    subtractSucc.comp (leftArity.fanout zero)
  let previousPort : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    subtractSucc.comp (firstSitePort.fanout zero)
  let predecessor : Program _ ℕ Input_booleanCSPCaiFuAdjacentControlsProgram N_booleanCSPCaiFuAdjacentControlsProgram :=
    (selectByBool N_booleanCSPCaiFuAdjacentControlsProgram).comp
      (isFirst.fanout (lastPort.fanout previousPort))
  exact firstRow.fanout (predecessor.fanout secondSite)

/-- The adjacent pair chord controls program computes the chord controls of two adjacent ports of a
    row. -/
@[simp] theorem caiFuAdjacentPairChordControlsProgram_run
    (base : RawCode) (row first second : ℕ) :
    caiFuAdjacentPairChordControlsProgram.run
      (base, (row, (first, second))) =
      let left := base.left.map Row.toNumeric
      let right := base.right.map Row.toNumeric
      let chosen := right[row]?.getD (0, [])
      let firstEdge := chosen.2[first]?.getD 0
      let secondEdge := chosen.2[second]?.getD 0
      let firstSite := (numericPortLookup firstEdge
        (numericPortTable left)).2
      let secondSite := (numericPortLookup secondEdge
        (numericPortTable left)).2
      let arity := (left[firstSite.1]?.getD (0, [])).2.length
      (firstSite.1,
        (if firstSite.2 = 0 then arity - 1 else firstSite.2 - 1,
          (secondSite.1, secondSite.2))) := by
  simp [caiFuAdjacentPairChordControlsProgram,
    RawCode.toNumeric, numericPortTableProgram_run,
    numericPortLookupProgram_run]

/-- On two typed ports of one selected right row, the paid numeric
lookup returns exactly the four proof-side insertion indices,
including the cyclic predecessor corner on the first left row. -/
theorem caiFuAdjacentPairChordControlsProgram_exact
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (selected : Fin base.right.length)
    (first second : Fin (base.right.get selected).ports.length)
    (hdifferent :
      (caiFuLeftSiteOfRight base hleft ⟨selected, first⟩).1 ≠
        (caiFuLeftSiteOfRight base hleft ⟨selected, second⟩).1) :
    let sites := caiFuAdjacentPairChordSites base hleft
      ⟨selected, first⟩ ⟨selected, second⟩ hdifferent
    caiFuAdjacentPairChordControlsProgram.run
      (base, (selected.val, (first.val, second.val))) =
      (sites.firstRow.val,
        (sites.firstPort.val,
          (sites.secondRow.val, sites.secondPort.val))) := by
  let firstLeft := caiFuLeftSiteOfRight base hleft
    (⟨selected, first⟩ : RowPort base.right)
  let secondLeft := caiFuLeftSiteOfRight base hleft
    (⟨selected, second⟩ : RowPort base.right)
  have hchosen :
      (base.right.map Row.toNumeric)[selected.val]?.getD (0, []) =
        (base.right.get selected).toNumeric := by
    simp [List.getElem?_map,
      List.getElem?_eq_getElem selected.isLt]
  have hfirstEdge :
      ((base.right.get selected).toNumeric).2[first.val]?.getD 0 =
        (edgeAt base.right ⟨selected, first⟩).val := by
    simp [Row.toNumeric, edgeAt, List.getElem?_map,
      List.getElem?_eq_getElem first.isLt]
  have hsecondEdge :
      ((base.right.get selected).toNumeric).2[second.val]?.getD 0 =
        (edgeAt base.right ⟨selected, second⟩).val := by
    simp [Row.toNumeric, edgeAt, List.getElem?_map,
      List.getElem?_eq_getElem second.isLt]
  have hfirstLookup : numericPortLookup
      (edgeAt base.right ⟨selected, first⟩).val
      (numericPortTable (base.left.map Row.toNumeric)) =
      ((edgeAt base.right ⟨selected, first⟩).val,
        (firstLeft.1.val, firstLeft.2.val)) := by
    simpa only [firstLeft,
      caiFuLeftSiteOfRight_edge base hleft
        (⟨selected, first⟩ : RowPort base.right)] using
      (numericPortLookup_rawRows base.left hleft firstLeft)
  have hsecondLookup : numericPortLookup
      (edgeAt base.right ⟨selected, second⟩).val
      (numericPortTable (base.left.map Row.toNumeric)) =
      ((edgeAt base.right ⟨selected, second⟩).val,
        (secondLeft.1.val, secondLeft.2.val)) := by
    simpa only [secondLeft,
      caiFuLeftSiteOfRight_edge base hleft
        (⟨selected, second⟩ : RowPort base.right)] using
      (numericPortLookup_rawRows base.left hleft secondLeft)
  have hleftRow :
      (base.left.map Row.toNumeric)[firstLeft.1.val]?.getD (0, []) =
        (base.left.get firstLeft.1).toNumeric := by
    simp [List.getElem?_map,
      List.getElem?_eq_getElem firstLeft.1.isLt]
  rw [caiFuAdjacentPairChordControlsProgram_run]
  dsimp only
  rw [hchosen, hfirstEdge, hsecondEdge,
    hfirstLookup, hsecondLookup, hleftRow]
  simp only [Row.toNumeric, List.length_map]
  change (firstLeft.1.val,
    (if firstLeft.2.val = 0 then
       (base.left.get firstLeft.1).ports.length - 1
     else firstLeft.2.val - 1,
      (secondLeft.1.val, secondLeft.2.val))) = _
  have hpred := caiFuLeftPort_predecessor_val base.left firstLeft
  simp only [caiFuAdjacentPairChordSites_firstRow,
    caiFuAdjacentPairChordSites_secondRow]
  rw [← hpred]
  rfl

/-- One paid word writer chooses its insertion corners from the current
code and the selected ordered right-row port pair. -/
noncomputable def caiFuAdjacentPairChordWordProgram
    (binaryLabel : ℕ) :
    Program (RawCode × (ℕ × (ℕ × ℕ))) (List Alphabet)
      Input_booleanCSPCaiFuAdjacentControlsProgram alphabetWordBitEncoding :=
  (caiFuDoubleOnePairChordWordProgram binaryLabel).comp
    ((projectFirst rawCodeBitEncoding NNN).fanout
      caiFuAdjacentPairChordControlsProgram)

/-- The automatic writer prints the exact physical chord code, even
when the original source contains repeated signature labels. -/
theorem caiFuAdjacentPairChordWordProgram_exact
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (selected : Fin base.right.length)
    (first second : Fin (base.right.get selected).ports.length)
    (hdifferent :
      (caiFuLeftSiteOfRight base hleft ⟨selected, first⟩).1 ≠
        (caiFuLeftSiteOfRight base hleft ⟨selected, second⟩).1)
    (binaryLabel : ℕ) :
    let sites := caiFuAdjacentPairChordSites base hleft
      ⟨selected, first⟩ ⟨selected, second⟩ hdifferent
    (caiFuAdjacentPairChordWordProgram binaryLabel).run
      (base, (selected.val, (first.val, second.val))) =
      encodeRawCode (caiFuDoubleOnePairChordCode base sites binaryLabel) := by
  simp only [caiFuAdjacentPairChordWordProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run,
    caiFuAdjacentPairChordControlsProgram_exact base hleft selected
      first second hdifferent]
  exact caiFuDoubleOnePairChordWordProgram_exact base _ binaryLabel

end SymPlGH.Bridge
