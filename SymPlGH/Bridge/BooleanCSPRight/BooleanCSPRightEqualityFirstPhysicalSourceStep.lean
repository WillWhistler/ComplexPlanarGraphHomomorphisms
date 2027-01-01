module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCountSourceCap
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityConditionalRawValid

/-!
# First literal EQ₂ occurrence on the complete planar source

This proof-carrying source step uses the literal selected right row
and its ordered numeric endpoints. The only geometry input is the two
RawCode planarity laws for distinct and self endpoints. Their proofs
are erased from the source-paid machine word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The two local planar surgery facts required to preserve a full
incidence certificate after one literal EQ₂ occurrence. -/
def RightEqualityPlaneSurgery
    (P : Presentation 2) (L : WeightedLanguage P.K 2) : Prop :=
  (∀ (input : FixedLanguageRawPlanarIncidenceSource P L)
      (selected : Fin input.val.1.constraints.length)
      (first second : Fin input.val.1.variableCount)
      (_hne : first ≠ second)
      (hscope : (input.val.1.constraints.get selected).scope =
        [first.val, second.val]),
      (input.spliceEqualityCode P L selected first second hscope).IsPlane) ∧
  (∀ (input : FixedLanguageRawPlanarIncidenceSource P L)
      (selected : Fin input.val.1.constraints.length)
      (vertex : Fin input.val.1.variableCount)
      (hscope : (input.val.1.constraints.get selected).scope =
        [vertex.val, vertex.val]),
      (input.selfEraseEqualityCode P L selected vertex hscope).IsPlane)

/-- One selected physical surgery at its exact ordered numeric ports. -/
noncomputable def rightEqualityPhysicalSourceStepAt
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    FixedLanguageRawPlanarIncidenceSource P L × Bool := by
  let code := input.val.1
  let newCode := code.eraseEqualityKeepSlot selected first second
  have hnew : newCode.WellFormed L.toIndexedArityFamily :=
    code.eraseEqualityKeepSlot_wellFormed
      L.toIndexedArityFamily selected first second
      (rightEquality_survivors_wellFormed L code
        input.property.wellFormed selected)
  by_cases hne : first = second
  · have hscopeSelf : (code.constraints.get selected).scope =
        [first.val, first.val] := by simpa [hne] using hscope
    have hnewSelf :
        (code.eraseEqualityKeepSlot selected first first).WellFormed
          L.toIndexedArityFamily := by
      simpa [newCode, hne] using hnew
    let raw := input.selfEraseEqualityCode P L
      selected first hscopeSelf
    have hvalid : RawPlanarIncidenceValid P L
        (newCode, raw) := by
      simpa [newCode, hne, raw] using
        (input.selfEraseEqualityCode_valid_of_plane P L L
          selected first hscopeSelf hnewSelf
          (hplane.2 input selected first hscopeSelf))
    exact (⟨(newCode, raw), hvalid⟩, false)
  · let raw := input.spliceEqualityCode P L
      selected first second hscope
    have hvalid : RawPlanarIncidenceValid P L
        (newCode, raw) :=
      input.spliceEqualityCode_valid_of_plane P L L
        selected first second hne hscope hnew
        (hplane.1 input selected first second hne hscope)
    exact (⟨(newCode, raw), hvalid⟩, true)

/-- The physical operation projects to the literal numeric row
deletion and its distinct-endpoint marker. -/
theorem rightEqualityPhysicalSourceStepAt_numeric
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    let result := rightEqualityPhysicalSourceStepAt P L hplane input
      selected first second hscope
    (result.1.val.1, result.2) =
      (rightEqualityRawMerge selected.val first.val second.val
        input.val.1, decide (first.val ≠ second.val)) := by
  by_cases hne : first = second
  · simp [rightEqualityPhysicalSourceStepAt, hne,
      rightEqualityRawMerge, RawInstance.eraseEqualityKeepSlot]
  · simp [rightEqualityPhysicalSourceStepAt, hne,
      rightEqualityRawMerge, RawInstance.eraseEqualityKeepSlot,
      Fin.val_inj]

/-- One complete planar source deletion, with the same distinct-port
marker as the paid numeric scanner. The first selected label is used
even if other equality rows precede or follow it. -/
noncomputable def rightEqualityFirstPhysicalSourceStep
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    FixedLanguageRawPlanarIncidenceSource P L × Bool := by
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
    exact rightEqualityPhysicalSourceStepAt P L hplane input
      selected first second hscope
  · exact (input, false)

/-- The complete proof-carrying physical step projects to exactly
the costed numeric first-row deletion and marker. -/
theorem rightEqualityFirstPhysicalSourceStep_numeric
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let result := rightEqualityFirstPhysicalSourceStep
      P L data hplane input
    (result.1.val.1, result.2) =
      rightEqualityFirstRawNumericStep data.label.val input.val.1 := by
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
    simp only [rightEqualityFirstPhysicalSourceStep,
      dite_eq_left hfound']
    change
      ((rightEqualityPhysicalSourceStepAt P L hplane input
        selected first second hscope).1.val.1,
        (rightEqualityPhysicalSourceStepAt P L hplane input
          selected first second hscope).2) =
        rightEqualityFirstRawNumericStep data.label.val code
    rw [rightEqualityPhysicalSourceStepAt_numeric]
    change rightEqualityFirstRawIndex data.label.val code <
      code.constraints.length at hfound'
    change rightEqualitySelectedEndpoints
      (rightEqualityFirstRawIndex data.label.val code) code =
        (first.val, second.val) at hread
    simp only [rightEqualityFirstRawNumericStep,
      ite_eq_left hfound', hread]
    rfl
  · have hfound' : ¬ rightEqualityFirstRawIndex data.label.val input.val.1 <
        input.val.1.constraints.length := hfound
    simp only [rightEqualityFirstPhysicalSourceStep,
      dite_eq_right hfound']
    change (code, false) =
      rightEqualityFirstRawNumericStep data.label.val code
    change ¬ rightEqualityFirstRawIndex data.label.val code <
      code.constraints.length at hfound'
    simp only [rightEqualityFirstRawNumericStep,
      ite_eq_right hfound']

end SymPlGH.Bridge
