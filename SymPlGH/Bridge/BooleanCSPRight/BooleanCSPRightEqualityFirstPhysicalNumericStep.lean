module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFirstPhysicalControls
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSourceCap
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityNumericPhysicalStep

/-!
# One paid simultaneous numeric and physical EQ₂ deletion

The selected row and its physical edge prefix come from the same
numeric source. The paid numeric rotation writer is activated only
when that row exists; the absent branch keeps the physical word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev R_booleanCSPRightEqualityFirstPhysicalNumericStep := RawInstance.complexityBitEncoding
abbrev C_booleanCSPRightEqualityFirstPhysicalNumericStep := numericCodeBitEncoding
abbrev I_booleanCSPRightEqualityFirstPhysicalNumericStep := prodBitEncoding R_booleanCSPRightEqualityFirstPhysicalNumericStep C_booleanCSPRightEqualityFirstPhysicalNumericStep
abbrev B_booleanCSPRightEqualityFirstPhysicalNumericStep := boolBitEncoding

/-- A total standard-TM2 step on a numeric CSP and a complete
numbered incidence word. It also prints the distinct-port bit. -/
noncomputable def rightEqualityFirstPhysicalNumericStepProgram
    (equalityLabel : ℕ) :
    Program (RawInstance × NumericCode)
      ((RawInstance × NumericCode) × Bool) I_booleanCSPRightEqualityFirstPhysicalNumericStep
      (prodBitEncoding I_booleanCSPRightEqualityFirstPhysicalNumericStep B_booleanCSPRightEqualityFirstPhysicalNumericStep) := by
  let source := projectFirst R_booleanCSPRightEqualityFirstPhysicalNumericStep C_booleanCSPRightEqualityFirstPhysicalNumericStep
  let physical := projectSecond R_booleanCSPRightEqualityFirstPhysicalNumericStep C_booleanCSPRightEqualityFirstPhysicalNumericStep
  let numeric := (rightEqualityFirstRawNumericStepProgram equalityLabel).comp source
  let nextSource := (projectFirst R_booleanCSPRightEqualityFirstPhysicalNumericStep B_booleanCSPRightEqualityFirstPhysicalNumericStep).comp numeric
  let marker := (projectSecond R_booleanCSPRightEqualityFirstPhysicalNumericStep B_booleanCSPRightEqualityFirstPhysicalNumericStep).comp numeric
  let controls := (rightEqualityFirstPhysicalControlsProgram equalityLabel).comp source
  let printed := rightEqualityNumericPhysicalStepProgram.comp
    (controls.fanout physical)
  let present := (rightEqualityFirstPresentProgram equalityLabel).comp source
  let nextPhysical := (selectByBool C_booleanCSPRightEqualityFirstPhysicalNumericStep).comp
    (present.fanout (printed.fanout physical))
  exact (nextSource.fanout nextPhysical).fanout marker

/-- The total run equation keeps the raw input physical word when
there is no selected EQ₂ row. -/
theorem rightEqualityFirstPhysicalNumericStepProgram_run
    (equalityLabel : ℕ) (source : RawInstance) (physical : NumericCode) :
    (rightEqualityFirstPhysicalNumericStepProgram equalityLabel).run
      (source, physical) =
      let numeric := rightEqualityFirstRawNumericStep equalityLabel source
      let selected := rightEqualityFirstRawIndex equalityLabel source
      ((numeric.1,
        if selected < source.constraints.length then
          rightEqualityNumericPhysicalStepProgram.run
            ((rightEqualityFirstPhysicalControlsProgram equalityLabel).run source,
              physical)
        else physical), numeric.2) := by
  simp only [rightEqualityFirstPhysicalNumericStepProgram,
    Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, selectByBool_run,
    rightEqualityFirstRawNumericStepProgram_run]
  by_cases h : rightEqualityFirstRawIndex equalityLabel source <
      source.constraints.length
  · simp [h, rightEqualityFirstPresentProgram_run]
  · simp [h, rightEqualityFirstPresentProgram_run]

/-- The selected physical writer is exactly the proof-carrying
source's distinct or self surgery at the same numeric controls. -/
theorem rightEqualityNumericPhysicalStepProgram_sourceAt
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    rightEqualityNumericPhysicalStepProgram.run
      ((input.val.1.scopePrefixCount selected,
        (selected.val, (first.val, second.val))),
        input.val.2.toNumeric) =
      (rightEqualityPhysicalSourceStepAt P L hplane input
        selected first second hscope).1.val.2.toNumeric := by
  by_cases hsame : first = second
  · subst second
    let raw := input.val.2
    let row : Fin raw.right.length :=
      ⟨selected.val, by rw [(input.rowCounts P L).2]; exact selected.isLt⟩
    have hbinary := input.selectedEquality_secondEdgeBound P L
      selected first first hscope
    have hpaid := rightEqualityNumericPhysicalStepProgram_checked_self
      raw (input.val.1.scopePrefixCount selected) hbinary row first.val
    simpa only [rightEqualityPhysicalSourceStepAt,
      dite_eq_left (show first = first by rfl),
      FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode] using hpaid
  · let raw := input.val.2
    let row : Fin raw.right.length :=
      ⟨selected.val, by rw [(input.rowCounts P L).2]; exact selected.isLt⟩
    let leftFirst : Fin raw.left.length :=
      ⟨first.val, by rw [(input.rowCounts P L).1]; exact first.isLt⟩
    let leftSecond : Fin raw.left.length :=
      ⟨second.val, by rw [(input.rowCounts P L).1]; exact second.isLt⟩
    have hbinary := input.selectedEquality_secondEdgeBound P L
      selected first second hscope
    have hdistinct : leftFirst ≠ leftSecond := by
      intro same
      have hval : leftFirst.val = leftSecond.val :=
        congrArg (fun x : Fin raw.left.length => x.val) same
      change first.val = second.val at hval
      exact hsame (Fin.ext hval)
    have hpaid := rightEqualityNumericPhysicalStepProgram_checked_splice
      raw (input.val.1.scopePrefixCount selected) hbinary row
      leftFirst leftSecond hdistinct
    simpa only [rightEqualityPhysicalSourceStepAt,
      dite_eq_right hsame,
      FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode] using hpaid

/-- On an actual certified incidence source, the paid simultaneous
writer agrees byte-for-byte with the proof-carrying physical step. -/
theorem rightEqualityFirstPhysicalNumericStepProgram_source
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let result := rightEqualityFirstPhysicalSourceStep P L data hplane input
    (rightEqualityFirstPhysicalNumericStepProgram data.label.val).run
      (input.val.1, input.val.2.toNumeric) =
        ((result.1.val.1, result.1.val.2.toNumeric), result.2) := by
  classical
  let code := input.val.1
  let index := rightEqualityFirstRawIndex data.label.val code
  by_cases hfound : index < code.constraints.length
  · let selected : Fin code.constraints.length := ⟨index, hfound⟩
    let hex := rightEqualityFirstRawIndex_binaryScope L code
      input.property.wellFormed data.label data.binary hfound
    let first : Fin code.variableCount := Classical.choose hex
    let hsecond := Classical.choose_spec hex
    let second : Fin code.variableCount := Classical.choose hsecond
    have hscope : (code.constraints.get selected).scope =
        [first.val, second.val] :=
      (Classical.choose_spec hsecond).1
    have hread : rightEqualitySelectedEndpoints index code =
        (first.val, second.val) :=
      (Classical.choose_spec hsecond).2
    have hfound' : rightEqualityFirstRawIndex data.label.val input.val.1 <
        input.val.1.constraints.length := hfound
    have hcontrols :
        (rightEqualityFirstPhysicalControlsProgram data.label.val).run code =
          (code.scopePrefixCount selected,
            (selected.val, (first.val, second.val))) := by
      apply rightEqualityFirstPhysicalControlsProgram_checked
        data.label.val code selected first second
      · rfl
      · exact hscope
    have hphysical := rightEqualityNumericPhysicalStepProgram_sourceAt
      P L hplane input selected first second hscope
    have hnumeric := rightEqualityPhysicalSourceStepAt_numeric
      P L hplane input selected first second hscope
    have hnumeric' :
        ((rightEqualityPhysicalSourceStepAt P L hplane input
          selected first second hscope).1.val.1,
          (rightEqualityPhysicalSourceStepAt P L hplane input
            selected first second hscope).2) =
        rightEqualityFirstRawNumericStep data.label.val code := by
      change _ = if index < code.constraints.length then
        (rightEqualityRawMerge index
          (rightEqualitySelectedEndpoints index code).1
          (rightEqualitySelectedEndpoints index code).2 code,
          decide ((rightEqualitySelectedEndpoints index code).1 ≠
            (rightEqualitySelectedEndpoints index code).2))
        else (code, false)
      rw [ite_eq_left hfound, hread]
      exact hnumeric
    simp only [rightEqualityFirstPhysicalSourceStep,
      dite_eq_left hfound']
    rw [rightEqualityFirstPhysicalNumericStepProgram_run]
    change
      (((rightEqualityFirstRawNumericStep data.label.val code).1,
        if index < code.constraints.length then
          rightEqualityNumericPhysicalStepProgram.run
            ((rightEqualityFirstPhysicalControlsProgram data.label.val).run code,
              input.val.2.toNumeric)
        else input.val.2.toNumeric),
        (rightEqualityFirstRawNumericStep data.label.val code).2) =
      (((rightEqualityPhysicalSourceStepAt P L hplane input
        selected first second hscope).1.val.1,
        (rightEqualityPhysicalSourceStepAt P L hplane input
          selected first second hscope).1.val.2.toNumeric),
        (rightEqualityPhysicalSourceStepAt P L hplane input
          selected first second hscope).2)
    rw [ite_eq_left hfound, hcontrols, hphysical]
    exact (congrArg (fun x : RawInstance × Bool =>
      ((x.1, (rightEqualityPhysicalSourceStepAt P L hplane input
        selected first second hscope).1.val.2.toNumeric), x.2))
      hnumeric').symm
  · have hfound' : ¬ rightEqualityFirstRawIndex data.label.val input.val.1 <
        input.val.1.constraints.length := hfound
    simp only [rightEqualityFirstPhysicalSourceStep,
      dite_eq_right hfound']
    rw [rightEqualityFirstPhysicalNumericStepProgram_run]
    change
      (((rightEqualityFirstRawNumericStep data.label.val code).1,
        if index < code.constraints.length then _ else input.val.2.toNumeric),
        (rightEqualityFirstRawNumericStep data.label.val code).2) =
      ((code, input.val.2.toNumeric), false)
    simp only [ite_eq_right hfound]
    change ¬ rightEqualityFirstRawIndex data.label.val code <
      code.constraints.length at hfound'
    simp [rightEqualityFirstRawNumericStep, hfound']

end SymPlGH.Bridge
