module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFirstRawScanProgram
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeIncidenceWord
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Paid controls for the physical equality row surgery

The first equality row is located in the ordered numeric constraint
list. Its physical edge block starts after all preceding scope entries.
The printer reads this prefix and the two ordered endpoints from the
same numeric source bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPRightEqualityFirstPhysicalControls := natBitEncoding
abbrev BooleanCSPRightEqualityFirstPhysicalControls.R := RawInstance.complexityBitEncoding
open BooleanCSPRightEqualityFirstPhysicalControls
abbrev C_booleanCSPRightEqualityFirstPhysicalControls := RawConstraint.bitEncoding
private abbrev LN := listBitEncoding N_booleanCSPRightEqualityFirstPhysicalControls

/-- Print the count of ordered right-port occurrences before an
arbitrary numeric constraint index. -/
noncomputable def rightEqualityScopePrefixProgram :
    Program (ℕ × RawInstance) ℕ (prodBitEncoding N_booleanCSPRightEqualityFirstPhysicalControls R) N_booleanCSPRightEqualityFirstPhysicalControls := by
  let index := projectFirst N_booleanCSPRightEqualityFirstPhysicalControls R
  let rows := RawInstance.constraintsFrameProgram.comp (projectSecond N_booleanCSPRightEqualityFirstPhysicalControls R)
  let prior := (takeFramedList C_booleanCSPRightEqualityFirstPhysicalControls).comp (index.fanout rows)
  let scopes := (mapFramedList RawConstraint.scopeProgram).comp prior
  let ports := (flattenFramedList N_booleanCSPRightEqualityFirstPhysicalControls).comp scopes
  exact ((lengthFramedList N_booleanCSPRightEqualityFirstPhysicalControls).comp ports).transport
    (fun input =>
      ((input.2.constraints.take input.1).flatMap RawConstraint.scope).length)
    (by
      intro input
      rcases input with ⟨i, code⟩
      simp [index, rows, prior, scopes, ports]
      have hmap : (List.length ∘ RawConstraint.scopeProgram.run) =
          (fun row => row.scope.length) := by
        funext row
        rfl
      rw [hmap])

/-- The scope prefix program returns the total scope length of the first `index` constraints. -/
@[simp] theorem rightEqualityScopePrefixProgram_run
    (index : ℕ) (code : RawInstance) :
    rightEqualityScopePrefixProgram.run (index, code) =
      ((code.constraints.take index).flatMap RawConstraint.scope).length :=
  rfl

/-- First selected row's physical start, numeric row number, and
ordered variable endpoints. On an absent row the total printer uses
the usual harmless defaults. -/
noncomputable def rightEqualityFirstPhysicalControlsProgram
    (equalityLabel : ℕ) :
    Program RawInstance (ℕ × (ℕ × (ℕ × ℕ))) R
      (prodBitEncoding N_booleanCSPRightEqualityFirstPhysicalControls (prodBitEncoding N_booleanCSPRightEqualityFirstPhysicalControls (prodBitEncoding N_booleanCSPRightEqualityFirstPhysicalControls N_booleanCSPRightEqualityFirstPhysicalControls))) := by
  let selected := rightEqualityFirstControlsProgram equalityLabel
  let index := (projectFirst N_booleanCSPRightEqualityFirstPhysicalControls (prodBitEncoding N_booleanCSPRightEqualityFirstPhysicalControls N_booleanCSPRightEqualityFirstPhysicalControls)).comp selected
  let start := rightEqualityScopePrefixProgram.comp
    (index.fanout (Program.identity R))
  exact start.fanout selected

/-- With `index` the position of the first equality constraint, the controls program returns the
    total scope length of the constraints before `index`, the index itself and its selected
    endpoints. -/
@[simp] theorem rightEqualityFirstPhysicalControlsProgram_run
    (equalityLabel : ℕ) (code : RawInstance) :
    (rightEqualityFirstPhysicalControlsProgram equalityLabel).run code =
      let index := rightEqualityFirstRawIndex equalityLabel code
      (((code.constraints.take index).flatMap RawConstraint.scope).length,
        (index, rightEqualitySelectedEndpoints index code)) := rfl

/-- On an actual binary equality occurrence, the printed tuple is
the exact typed row and the source's two ordered variable IDs. -/
theorem rightEqualityFirstPhysicalControlsProgram_checked
    (equalityLabel : ℕ) (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hindex : rightEqualityFirstRawIndex equalityLabel code = selected.val)
    (hscope : (code.constraints.get selected).scope =
      [first.val, second.val]) :
    (rightEqualityFirstPhysicalControlsProgram equalityLabel).run code =
      (code.scopePrefixCount selected,
        (selected.val, (first.val, second.val))) := by
  simp only [rightEqualityFirstPhysicalControlsProgram_run, hindex]
  rw [rightEqualitySelectedEndpoints_checked code selected first second hscope]
  rfl

end SymPlGH.Bridge
