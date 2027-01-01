module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityNumericPorts
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSelfErase
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import Mathlib.Data.List.Indexes

/-!
# The literal numeric right equality splice

One step preserves the labels of every surviving row. The first
variable receives the two cut words, the second variable retains an
empty slot, and a self occurrence only removes the selected edges.
The exact run equations identify the numeric output with the two
physical constructors used for planarity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPRightEqualityNumericPhysicalStep := natBitEncoding
abbrev LN_booleanCSPRightEqualityNumericPhysicalStep := listBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep
abbrev Pair_booleanCSPRightEqualityNumericPhysicalStep := prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep
abbrev BooleanCSPRightEqualityNumericPhysicalStep.RowEncoding := numericRowBitEncoding
open BooleanCSPRightEqualityNumericPhysicalStep
abbrev RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep := listBitEncoding RowEncoding
abbrev BooleanCSPRightEqualityNumericPhysicalStep.CodeEncoding := numericCodeBitEncoding
abbrev StartRow := prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep RowEncoding
abbrev LeftParams := prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep
abbrev LeftAssigned := prodBitEncoding LeftParams LN_booleanCSPRightEqualityNumericPhysicalStep
abbrev LeftEntry := prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep RowEncoding

noncomputable def rightEqualityNumericSurvivingRowProgram :
    Program (ℕ × NumericRow) NumericRow StartRow RowEncoding := by
  let start := projectFirst N_booleanCSPRightEqualityNumericPhysicalStep RowEncoding
  let row := projectSecond N_booleanCSPRightEqualityNumericPhysicalStep RowEncoding
  let label := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep LN_booleanCSPRightEqualityNumericPhysicalStep).comp row
  let ports := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep LN_booleanCSPRightEqualityNumericPhysicalStep).comp row
  exact label.fanout (rightEqualityNumericSurvivingPortsProgram.comp (start.fanout ports))

@[simp] theorem rightEqualityNumericSurvivingRowProgram_run (start : ℕ) (row : NumericRow) :
    rightEqualityNumericSurvivingRowProgram.run (start, row) =
      (row.1, rightEqualityNumericSurvivingPortsProgram.run (start, row.2)) := by
  simp only [rightEqualityNumericSurvivingRowProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

private theorem rightEqualityNumericSurvivingRowProgram_checked
    {edgeCount : ℕ} (start : ℕ) (binary : start + 1 < edgeCount) (row : Row edgeCount) :
    rightEqualityNumericSurvivingRowProgram.run (start, row.toNumeric) =
      (rightEqualitySurvivingRow edgeCount start binary row).toNumeric := by
  rw [rightEqualityNumericSurvivingRowProgram_run]
  exact congrArg (fun ports => (row.label, ports))
    (rightEqualityNumericSurvivingPortsProgram_checked start binary row.ports)

noncomputable def rightEqualityNumericLeftEntryProgram :
    Program (((ℕ × (ℕ × ℕ)) × List ℕ) × (ℕ × NumericRow)) NumericRow
      (prodBitEncoding LeftAssigned LeftEntry) RowEncoding := by
  let params := projectFirst LeftAssigned LeftEntry
  let entry := projectSecond LeftAssigned LeftEntry
  let controls := (projectFirst LeftParams LN_booleanCSPRightEqualityNumericPhysicalStep).comp params
  let start := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep).comp controls
  let endpoints := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep).comp controls
  let first := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep).comp endpoints
  let second := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep).comp endpoints
  let cutJoined := (projectSecond LeftParams LN_booleanCSPRightEqualityNumericPhysicalStep).comp params
  let index := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep RowEncoding).comp entry
  let row := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep RowEncoding).comp entry
  let label := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep LN_booleanCSPRightEqualityNumericPhysicalStep).comp row
  let ports := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep LN_booleanCSPRightEqualityNumericPhysicalStep).comp row
  let surviving := rightEqualityNumericSurvivingPortsProgram.comp (start.fanout ports)
  let empty := constant (prodBitEncoding LeftAssigned LeftEntry) LN_booleanCSPRightEqualityNumericPhysicalStep []
  let isFirst := equal.comp (index.fanout first)
  let isSecond := equal.comp (index.fanout second)
  let rest := (selectByBool LN_booleanCSPRightEqualityNumericPhysicalStep).comp (isSecond.fanout (empty.fanout surviving))
  let result := (selectByBool LN_booleanCSPRightEqualityNumericPhysicalStep).comp (isFirst.fanout (cutJoined.fanout rest))
  exact label.fanout result

@[simp] theorem rightEqualityNumericLeftEntryProgram_run
    (start first second : ℕ) (joined : List ℕ) (index : ℕ) (row : NumericRow) :
    rightEqualityNumericLeftEntryProgram.run (((start, (first, second)), joined), (index, row)) =
      (row.1, if index = first then joined else if index = second then []
        else rightEqualityNumericSurvivingPortsProgram.run (start, row.2)) := by
  simp only [rightEqualityNumericLeftEntryProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectByBool_run, equal_run, constant_run, decide_eq_true_eq]

noncomputable def rightEqualityNumericSpliceLeftRowsProgram :
    Program ((ℕ × (ℕ × ℕ)) × List NumericRow) (List NumericRow)
      (prodBitEncoding LeftParams RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep) RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep := by
  let controls := projectFirst LeftParams RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep
  let rows := projectSecond LeftParams RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep
  let start := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep).comp controls
  let endpoints := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep).comp controls
  let first := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep).comp endpoints
  let second := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep).comp endpoints
  let firstRow := (selectFramedListGetD RowEncoding (0, [])).comp (first.fanout rows)
  let secondRow := (selectFramedListGetD RowEncoding (0, [])).comp (second.fanout rows)
  let firstPorts := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep LN_booleanCSPRightEqualityNumericPhysicalStep).comp firstRow
  let secondPorts := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep LN_booleanCSPRightEqualityNumericPhysicalStep).comp secondRow
  let firstCut := rightEqualityNumericCutAfterProgram.comp (start.fanout (start.fanout firstPorts))
  let secondCut := rightEqualityNumericCutAfterProgram.comp
    (start.fanout ((successor.comp start).fanout secondPorts))
  let joined := (appendFramedList N_booleanCSPRightEqualityNumericPhysicalStep).comp (firstCut.fanout secondCut)
  exact (indexedRetainedWordRow rightEqualityNumericLeftEntryProgram).comp
    ((controls.fanout joined).fanout rows)

@[simp] theorem rightEqualityNumericSpliceLeftRowsProgram_run
    (start first second : ℕ) (rows : List NumericRow) :
    rightEqualityNumericSpliceLeftRowsProgram.run ((start, (first, second)), rows) =
      rows.mapIdx (fun index row =>
        (row.1, if index = first then
          rightEqualityNumericCutAfterProgram.run (start, (start, (rows[first]?.getD (0, [])).2)) ++
            rightEqualityNumericCutAfterProgram.run (start, (start + 1, (rows[second]?.getD (0, [])).2))
        else if index = second then []
        else rightEqualityNumericSurvivingPortsProgram.run (start, row.2))) := by
  simp only [rightEqualityNumericSpliceLeftRowsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, successor_run, appendFramedList_run,
    indexedRetainedWordRow_run, rightEqualityNumericLeftEntryProgram_run]

private theorem rightEqualityNumericSpliceLeftRowsProgram_checked
    (base : RawCode) (start : ℕ) (binary : start + 1 < base.edgeCount)
    (first second : Fin base.left.length) :
    rightEqualityNumericSpliceLeftRowsProgram.run
        ((start, (first.val, second.val)), base.left.map Row.toNumeric) =
      (rightEqualitySpliceLeftRows base start binary first second).map Row.toNumeric := by
  have get (position : Fin base.left.length) :
      ((base.left.map Row.toNumeric)[position.val]?).getD (0, []) = (base.left.get position).toNumeric := by
    simp [position.isLt]
  have firstCut := rightEqualityNumericCutAfterProgram_checked start binary
    (base.left.get first).ports (⟨start, by omega⟩ : Fin base.edgeCount)
  have secondCut := rightEqualityNumericCutAfterProgram_checked start binary
    (base.left.get second).ports (⟨start + 1, binary⟩ : Fin base.edgeCount)
  simp only [rightEqualityNumericSpliceLeftRowsProgram_run, get,
    Row.toNumeric, firstCut, secondCut]
  apply List.ext_getElem
  · simp [rightEqualitySpliceLeftRows]
  · intro index leftBound rightBound
    have indexBound : index < base.left.length := by simpa using leftBound
    let port : Fin base.left.length := ⟨index, indexBound⟩
    have pointFirst : port = first ↔ index = first.val := Fin.ext_iff
    have pointSecond : port = second ↔ index = second.val := Fin.ext_iff
    simp only [List.getElem_mapIdx, List.getElem_map, rightEqualitySpliceLeftRows,
      List.getElem_ofFn]
    change _ = Row.toNumeric (if port = first then _ else if port = second then _ else _)
    by_cases atFirst : index = first.val
    · have site := pointFirst.mpr atFirst
      simp only [ite_eq_left atFirst, ite_eq_left site, Row.toNumeric, List.map_append]
      have label := congrArg (fun i => (base.left.get i).label) site
      change base.left[index].label = _ at label
      rw [label]
    · by_cases atSecond : index = second.val
      · have miss := mt pointFirst.mp atFirst
        have site := pointSecond.mpr atSecond
        simp only [ite_eq_right atFirst, ite_eq_left atSecond, ite_eq_right miss, ite_eq_left site,
          Row.toNumeric, List.map_nil]
        have label := congrArg (fun i => (base.left.get i).label) site
        change base.left[index].label = _ at label
        rw [label]
      · have firstMiss := mt pointFirst.mp atFirst
        have secondMiss := mt pointSecond.mp atSecond
        simp only [ite_eq_right atFirst, ite_eq_right atSecond, ite_eq_right firstMiss, ite_eq_right secondMiss,
          Row.toNumeric, rightEqualitySurvivingRow]
        exact congrArg (fun ports => ((base.left.get port).label, ports))
          (rightEqualityNumericSurvivingPortsProgram_checked start binary (base.left.get port).ports)

noncomputable def rightEqualityNumericEraseRightRowsProgram :
    Program ((ℕ × ℕ) × List NumericRow) (List NumericRow)
      (prodBitEncoding Pair_booleanCSPRightEqualityNumericPhysicalStep RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep) RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep := by
  let params := projectFirst Pair_booleanCSPRightEqualityNumericPhysicalStep RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep
  let rows := projectSecond Pair_booleanCSPRightEqualityNumericPhysicalStep RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep
  let start := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep).comp params
  let selected := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep N_booleanCSPRightEqualityNumericPhysicalStep).comp params
  let remaining := (projectSecond (optionBitEncoding RowEncoding) RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep).comp
    ((selectEraseFramedList RowEncoding).comp (selected.fanout rows))
  exact (retainedWordRow rightEqualityNumericSurvivingRowProgram).comp (start.fanout remaining)

@[simp] theorem rightEqualityNumericEraseRightRowsProgram_run
    (start selected : ℕ) (rows : List NumericRow) :
    rightEqualityNumericEraseRightRowsProgram.run ((start, selected), rows) =
      (rows.eraseIdx selected).map (fun row => rightEqualityNumericSurvivingRowProgram.run (start, row)) := by
  simp only [rightEqualityNumericEraseRightRowsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectEraseFramedList_run, retainedWordRow_run]

private theorem rightEqualityNumericEraseRightRowsProgram_checked
    (base : RawCode) (start : ℕ) (binary : start + 1 < base.edgeCount) (selected : Fin base.right.length) :
    rightEqualityNumericEraseRightRowsProgram.run ((start, selected.val), base.right.map Row.toNumeric) =
      (rightEqualitySpliceRightRows base start binary selected).map Row.toNumeric := by
  simp only [rightEqualityNumericEraseRightRowsProgram_run, rightEqualitySpliceRightRows,
    List.eraseIdx_map, List.map_map, Function.comp_def]
  exact List.map_congr_left (fun row _ => rightEqualityNumericSurvivingRowProgram_checked start binary row)

/-- Consecutive edge block start, selected right row, and its two
left endpoint rows. -/
abbrev RightEqualityNumericPhysicalControls := ℕ × (ℕ × (ℕ × ℕ))

/-- The bit encoding of `RightEqualityNumericPhysicalControls`. -/
abbrev rightEqualityNumericPhysicalControlsEncoding : BitEncoding RightEqualityNumericPhysicalControls :=
  prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep (prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep)

/-- Print the full physical EQ₂ departure code on every numeric
input. The source selects the branch by the equality of the endpoint
indices. Bounds and incidence are proved at the typed caller. -/
noncomputable def rightEqualityNumericPhysicalStepProgram :
    Program (RightEqualityNumericPhysicalControls × NumericCode) NumericCode
      (prodBitEncoding rightEqualityNumericPhysicalControlsEncoding numericCodeBitEncoding)
      numericCodeBitEncoding := by
  let G := rightEqualityNumericPhysicalControlsEncoding
  let params := projectFirst G CodeEncoding
  let code := projectSecond G CodeEncoding
  let start := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep (prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep)).comp params
  let rest := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep (prodBitEncoding N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep)).comp params
  let selected := (projectFirst N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep).comp rest
  let endpoints := (projectSecond N_booleanCSPRightEqualityNumericPhysicalStep Pair_booleanCSPRightEqualityNumericPhysicalStep).comp rest
  let left := (numericSideProgram false).comp code
  let right := (numericSideProgram true).comp code
  let edgeCount := subtract.comp ((numericCountProgram.comp code).fanout
    (constant (prodBitEncoding G CodeEncoding) N_booleanCSPRightEqualityNumericPhysicalStep 2))
  let self := equal.comp endpoints
  let leftErased := (retainedWordRow rightEqualityNumericSurvivingRowProgram).comp (start.fanout left)
  let leftSpliced := rightEqualityNumericSpliceLeftRowsProgram.comp ((start.fanout endpoints).fanout left)
  let newLeft := (selectByBool RowsEncoding_booleanCSPRightEqualityNumericPhysicalStep).comp (self.fanout (leftErased.fanout leftSpliced))
  let newRight := rightEqualityNumericEraseRightRowsProgram.comp ((start.fanout selected).fanout right)
  exact edgeCount.fanout (newLeft.fanout newRight)

/-- With distinct endpoints this writer gives the exact printed
fused rotation, including the isolated second slot. -/
theorem rightEqualityNumericPhysicalStepProgram_checked_splice
    (base : RawCode) (start : ℕ) (binary : start + 1 < base.edgeCount)
    (selected : Fin base.right.length) (first second : Fin base.left.length) (distinct : first ≠ second) :
    rightEqualityNumericPhysicalStepProgram.run ((start, (selected.val, (first.val, second.val))), base.toNumeric) =
      (rightEqualityPhysicalSpliceCode base start binary selected first second).toNumeric := by
  have different : first.val ≠ second.val := fun same => distinct (Fin.ext same)
  simp only [rightEqualityNumericPhysicalStepProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, equal_run, selectByBool_run,
    decide_eq_true_eq, different, ite_false, subtract_run, numericCountProgram, numericSideProgram,
    Bool.false_eq_true, ite_true, rightEqualityPhysicalSpliceCode, RawCode.toNumeric]
  rw [rightEqualityNumericSpliceLeftRowsProgram_checked base start binary first second,
    rightEqualityNumericEraseRightRowsProgram_checked base start binary selected]

/-- With coincident endpoints this writer gives the exact printed
self-erasure rotation, with every old vertex row retained. -/
theorem rightEqualityNumericPhysicalStepProgram_checked_self
    (base : RawCode) (start : ℕ) (binary : start + 1 < base.edgeCount)
    (selected : Fin base.right.length) (vertex : ℕ) :
    rightEqualityNumericPhysicalStepProgram.run ((start, (selected.val, (vertex, vertex))), base.toNumeric) =
      (rightEqualityPhysicalSelfEraseCode base start binary selected).toNumeric := by
  simp only [rightEqualityNumericPhysicalStepProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, equal_run, selectByBool_run,
    decide_eq_true_eq, ite_true, subtract_run, numericCountProgram, numericSideProgram,
    Bool.false_eq_true, ite_false, rightEqualityPhysicalSelfEraseCode, RawCode.toNumeric]
  rw [rightEqualityNumericEraseRightRowsProgram_checked base start binary selected]
  congr 2
  simp only [retainedWordRow_run, List.map_map, Function.comp_def]
  exact List.map_congr_left (fun row _ => rightEqualityNumericSurvivingRowProgram_checked start binary row)

end SymPlGH.Bridge
