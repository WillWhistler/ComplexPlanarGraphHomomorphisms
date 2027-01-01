module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Problem.CSPFirstScopeProgram

/-!
# Paid first right-equality row scan

The selector reads the physical ordered constraint list and returns
the first row with the fixed appended EQ₂ label. Absence is marked by
the list length. The scope reader retains both ordered endpoints,
including the self-equality case.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPRightEqualityFirstRawScanProgram := natBitEncoding
abbrev BooleanCSPRightEqualityFirstRawScanProgram.LN := listBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram
open BooleanCSPRightEqualityFirstRawScanProgram
abbrev C_booleanCSPRightEqualityFirstRawScanProgram := RawConstraint.bitEncoding
private abbrev LC := listBitEncoding C_booleanCSPRightEqualityFirstRawScanProgram
abbrev BooleanCSPRightEqualityFirstRawScanProgram.R := RawInstance.complexityBitEncoding

/-- The first fixed-label row, or the row count when absent. -/
def rightEqualityFirstRawIndex (equalityLabel : ℕ)
    (code : RawInstance) : ℕ :=
  (code.constraints.map RawConstraint.label).idxOf equalityLabel

/-- A standard-TM2 scan of all ordered source row labels. -/
noncomputable def rightEqualityFirstRawIndexProgram
    (equalityLabel : ℕ) : Program RawInstance ℕ R N_booleanCSPRightEqualityFirstRawScanProgram := by
  let labels := (mapFramedList RawConstraint.labelProgram).comp
    RawInstance.constraintsFrameProgram
  let target := constant R N_booleanCSPRightEqualityFirstRawScanProgram equalityLabel
  exact ((firstIndexFramedList N_booleanCSPRightEqualityFirstRawScanProgram).comp (target.fanout labels)).transport
    (rightEqualityFirstRawIndex equalityLabel) (by
      intro code
      have hr : RawConstraint.labelProgram.run = RawConstraint.label := by
        funext row
        rfl
      simp [rightEqualityFirstRawIndex, labels, target, hr])

/-- The first index program finds the first equality constraint. -/
@[simp] theorem rightEqualityFirstRawIndexProgram_run
    (equalityLabel : ℕ) (code : RawInstance) :
    (rightEqualityFirstRawIndexProgram equalityLabel).run code =
      rightEqualityFirstRawIndex equalityLabel code := rfl

/-- The selected row's scope, with an empty-list value at the absence
sentinel. -/
def rightEqualitySelectedScope (index : ℕ)
    (code : RawInstance) : List ℕ :=
  (code.constraints[index]?).map RawConstraint.scope |>.getD []

/-- The selected row and its ordered port word are read from one
framed constraint list. -/
noncomputable def rightEqualitySelectedScopeProgram :
    Program (ℕ × RawInstance) (List ℕ)
      (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram R) LN := by
  let index := projectFirst N_booleanCSPRightEqualityFirstRawScanProgram R
  let rows := RawInstance.constraintsFrameProgram.comp
    (projectSecond N_booleanCSPRightEqualityFirstRawScanProgram R)
  let selected := (selectFramedListGetD C_booleanCSPRightEqualityFirstRawScanProgram ⟨0, []⟩).comp
    (index.fanout rows)
  exact (RawConstraint.scopeProgram.comp selected).transport
    (fun input => rightEqualitySelectedScope input.1 input.2) (by
      intro input
      rcases input with ⟨i, code⟩
      simp [rightEqualitySelectedScope, selected, rows, index]
      cases h : code.constraints[i]? <;> simp)

/-- The selected scope program reads the scope of the selected constraint. -/
@[simp] theorem rightEqualitySelectedScopeProgram_run
    (index : ℕ) (code : RawInstance) :
    rightEqualitySelectedScopeProgram.run (index, code) =
      rightEqualitySelectedScope index code := rfl

/-- Both ordered endpoints are read with harmless zero defaults on
malformed rows. Valid EQ₂ rows have exactly these two entries. -/
def rightEqualitySelectedEndpoints (index : ℕ)
    (code : RawInstance) : ℕ × ℕ :=
  let scope := rightEqualitySelectedScope index code
  (scope[0]?.getD 0, scope[1]?.getD 0)

/-- A standard-TM2 reader for the two ordered EQ₂ ports. -/
noncomputable def rightEqualitySelectedEndpointsProgram :
    Program (ℕ × RawInstance) (ℕ × ℕ)
      (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram R) (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram N_booleanCSPRightEqualityFirstRawScanProgram) := by
  let scope := rightEqualitySelectedScopeProgram
  let first := (selectFramedListGetD N_booleanCSPRightEqualityFirstRawScanProgram 0).comp
    ((constant (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram R) N_booleanCSPRightEqualityFirstRawScanProgram 0).fanout scope)
  let second := (selectFramedListGetD N_booleanCSPRightEqualityFirstRawScanProgram 0).comp
    ((constant (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram R) N_booleanCSPRightEqualityFirstRawScanProgram 1).fanout scope)
  exact (first.fanout second).transport
    (fun input => rightEqualitySelectedEndpoints input.1 input.2) (by
      intro input
      rcases input with ⟨i, code⟩
      simp [rightEqualitySelectedEndpoints, first, second, scope])

/-- The selected endpoints program reads the two endpoints of the selected constraint. -/
@[simp] theorem rightEqualitySelectedEndpointsProgram_run
    (index : ℕ) (code : RawInstance) :
    rightEqualitySelectedEndpointsProgram.run (index, code) =
      rightEqualitySelectedEndpoints index code := rfl

/-- Under the checked binary scope, the paid readout is literally the
typed first and second variable, even when they coincide. -/
theorem rightEqualitySelectedEndpoints_checked
    (code : RawInstance) (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hscope : (code.constraints.get selected).scope =
      [first.val, second.val]) :
    rightEqualitySelectedEndpoints selected.val code =
      (first.val, second.val) := by
  have hscope' : code.constraints[selected.val].scope =
      [first.val, second.val] := by
    simpa [List.get_eq_getElem] using hscope
  simp [rightEqualitySelectedEndpoints,
    rightEqualitySelectedScope, selected.isLt, hscope']

/-- The complete selected index and ordered pair of variable IDs. -/
noncomputable def rightEqualityFirstControlsProgram
    (equalityLabel : ℕ) :
    Program RawInstance (ℕ × (ℕ × ℕ)) R
      (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram N_booleanCSPRightEqualityFirstRawScanProgram)) := by
  let index := rightEqualityFirstRawIndexProgram equalityLabel
  let endpoints := rightEqualitySelectedEndpointsProgram.comp
    (index.fanout (Program.identity R))
  exact index.fanout endpoints

/-- The first controls program returns the first equality index and its endpoints. -/
@[simp] theorem rightEqualityFirstControlsProgram_run
    (equalityLabel : ℕ) (code : RawInstance) :
    (rightEqualityFirstControlsProgram equalityLabel).run code =
      (rightEqualityFirstRawIndex equalityLabel code,
        rightEqualitySelectedEndpoints
          (rightEqualityFirstRawIndex equalityLabel code) code) := rfl

/-- The branch bit is true exactly when the first-label scanner found
a physical right occurrence. -/
noncomputable def rightEqualityFirstPresentProgram
    (equalityLabel : ℕ) : Program RawInstance Bool R boolBitEncoding := by
  let index := rightEqualityFirstRawIndexProgram equalityLabel
  let rows := RawInstance.constraintsFrameProgram
  exact (optionIsSome C_booleanCSPRightEqualityFirstRawScanProgram).comp
    ((selectOptionalFramedList C_booleanCSPRightEqualityFirstRawScanProgram).comp (index.fanout rows))

/-- The presence program decides whether the instance has a right equality. -/
@[simp] theorem rightEqualityFirstPresentProgram_run
    (equalityLabel : ℕ) (code : RawInstance) :
    (rightEqualityFirstPresentProgram equalityLabel).run code =
      (code.constraints[rightEqualityFirstRawIndex equalityLabel code]?).isSome :=
  rfl

/-- One total numeric step. A missing equality label leaves the code
unchanged. A selected row is removed with ordered variable fusion;
the Boolean records whether its two endpoints were distinct. -/
def rightEqualityFirstRawNumericStep
    (equalityLabel : ℕ) (code : RawInstance) : RawInstance × Bool :=
  let index := rightEqualityFirstRawIndex equalityLabel code
  if index < code.constraints.length then
    let pair := rightEqualitySelectedEndpoints index code
    (rightEqualityRawMerge index pair.1 pair.2 code,
      decide (pair.1 ≠ pair.2))
  else (code, false)

/-- The numeric branch and its correction marker are both printed by
standard TM2s. This step is total on malformed raw inputs. -/
noncomputable def rightEqualityFirstRawNumericStepProgram
    (equalityLabel : ℕ) :
    Program RawInstance (RawInstance × Bool) R
      (prodBitEncoding R boolBitEncoding) := by
  let controls := rightEqualityFirstControlsProgram equalityLabel
  let merged := rightEqualityRawMergeProgram.comp
    (controls.fanout (Program.identity R))
  let present := rightEqualityFirstPresentProgram equalityLabel
  let code := (selectByBool R).comp
    (present.fanout (merged.fanout (Program.identity R)))
  let endpoints := (projectSecond N_booleanCSPRightEqualityFirstRawScanProgram (prodBitEncoding N_booleanCSPRightEqualityFirstRawScanProgram N_booleanCSPRightEqualityFirstRawScanProgram)).comp controls
  let same := equal.comp endpoints
  let different := (ofFiniteDomain boolBitEncoding boolBitEncoding
    Bool.not).comp same
  let marked := andBoolProgram.comp (present.fanout different)
  exact (code.fanout marked).transport
    (rightEqualityFirstRawNumericStep equalityLabel) (by
      intro input
      simp [rightEqualityFirstRawNumericStep, code, marked, different,
        same, endpoints, present, merged, controls,
        rightEqualityFirstPresentProgram_run,
        rightEqualityFirstControlsProgram_run]
      by_cases h : rightEqualityFirstRawIndex equalityLabel input <
          input.constraints.length
      · simp [h]
        constructor
        · exact rightEqualityRawMergeProgram_run _ _ _ _
        · exact equal_run _ _
      · simp [h])

/-- The first step program removes the first right equality. -/
@[simp] theorem rightEqualityFirstRawNumericStepProgram_run
    (equalityLabel : ℕ) (code : RawInstance) :
    (rightEqualityFirstRawNumericStepProgram equalityLabel).run code =
      rightEqualityFirstRawNumericStep equalityLabel code := rfl

end SymPlGH.Bridge
