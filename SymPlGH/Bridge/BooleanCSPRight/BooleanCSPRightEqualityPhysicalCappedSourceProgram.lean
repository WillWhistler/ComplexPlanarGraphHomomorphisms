module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalPaidTrace
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram

/-!
# Source-paid all-occurrence physical EQ₂ scanner

The complete encoded planar incidence source pays the unary state
cap and the one-marker-per-original-row clock. The capped TM2 fold
prints the exact final numeric CSP, full numbered rotation code and
distinct-endpoint count on every certified input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev R_booleanCSPRightEqualityPhysicalCappedSourceProgram := RawInstance.complexityBitEncoding
abbrev C_booleanCSPRightEqualityPhysicalCappedSourceProgram := numericCodeBitEncoding
abbrev I_booleanCSPRightEqualityPhysicalCappedSourceProgram := prodBitEncoding R_booleanCSPRightEqualityPhysicalCappedSourceProgram C_booleanCSPRightEqualityPhysicalCappedSourceProgram
abbrev S_booleanCSPRightEqualityPhysicalCappedSourceProgram := rightEqualityPhysicalFoldStateBitEncoding
abbrev U_booleanCSPRightEqualityPhysicalCappedSourceProgram := unaryNatBitEncoding
private abbrev M := listBitEncoding unitBitEncoding
abbrev Source_booleanCSPRightEqualityPhysicalCappedSourceProgram := prodBitEncoding R_booleanCSPRightEqualityPhysicalCappedSourceProgram rawCodeBitEncoding

def emptyPhysicalCountState : (RawInstance × NumericCode) × ℕ :=
  ((⟨0, []⟩, (0, [], [])), 0)

/-- A total capped standard-TM2 fold. The reset branch handles
malformed words and oversized states; certified source prefixes avoid
that branch under the paid cubic cap. -/
noncomputable def rightEqualityPhysicalCappedFoldProgram
    (equalityLabel : ℕ) :
    Program ((ℕ × ((RawInstance × NumericCode) × ℕ)) × List Unit)
      ((RawInstance × NumericCode) × ℕ)
      (inputEncoding (cappedThreadStateEncoding S_booleanCSPRightEqualityPhysicalCappedSourceProgram) unitBitEncoding) S_booleanCSPRightEqualityPhysicalCappedSourceProgram :=
  (projectSecond U_booleanCSPRightEqualityPhysicalCappedSourceProgram S_booleanCSPRightEqualityPhysicalCappedSourceProgram).comp
    (cappedThreadFold S_booleanCSPRightEqualityPhysicalCappedSourceProgram unitBitEncoding
      (rightEqualityPhysicalMarkerStepProgram equalityLabel)
      emptyPhysicalCountState)

/-- An exact physical-prefix cap prevents every reset branch. -/
theorem rightEqualityPhysicalCappedFoldProgram_exact
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let initial := ((input.val.1, input.val.2.toNumeric), 0)
    let cap := rightEqualityPhysicalSourceCap L initial.1
    (rightEqualityPhysicalCappedFoldProgram data.label.val).run
      ((cap, initial), List.replicate input.val.1.constraints.length ()) =
        rightEqualityPhysicalPaidTrace data.label.val initial
          (List.replicate input.val.1.constraints.length ()) := by
  let initial := ((input.val.1, input.val.2.toNumeric), 0)
  let cap := rightEqualityPhysicalSourceCap L initial.1
  have hprefix : ∀ consumed remaining,
      List.replicate input.val.1.constraints.length () =
        consumed ++ remaining →
      S_booleanCSPRightEqualityPhysicalCappedSourceProgram.size
        (stateAfter (rightEqualityPhysicalMarkerStepProgram
          data.label.val).run initial consumed) ≤ cap := by
    intro consumed remaining hsplit
    have htrace := rightEqualityPhysicalPaidTrace_source P L
      data hplane input 0 consumed
    change stateAfter (rightEqualityPhysicalMarkerStepProgram
      data.label.val).run initial consumed = _ at htrace
    rw [htrace]
    exact rightEqualityPhysicalSourceCap_fits P L data hplane
      input consumed remaining hsplit
  have hfold := cappedThreadFold_run_of_prefixBound
    S_booleanCSPRightEqualityPhysicalCappedSourceProgram unitBitEncoding
    (rightEqualityPhysicalMarkerStepProgram data.label.val)
    emptyPhysicalCountState initial cap
    (List.replicate input.val.1.constraints.length ()) hprefix
  change
    ((cappedThreadFold S_booleanCSPRightEqualityPhysicalCappedSourceProgram unitBitEncoding
      (rightEqualityPhysicalMarkerStepProgram data.label.val)
      emptyPhysicalCountState).run
        ((cap, initial), List.replicate input.val.1.constraints.length ())).2 = _
  rw [hfold]
  rfl

/-- Extract the numeric CSP and physical rotation word from the
complete proof-erased source bytes with a paid standard TM2. -/
noncomputable def rightEqualityPhysicalInitialProgram
    (P : Presentation 2) (L : WeightedLanguage P.K 2) :
    Program (FixedLanguageRawPlanarIncidenceSource P L)
      (RawInstance × NumericCode)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P L) I_booleanCSPRightEqualityPhysicalCappedSourceProgram := by
  let pair := (Program.identity Source_booleanCSPRightEqualityPhysicalCappedSourceProgram).restrictInput
    (predicate := RawPlanarIncidenceValid P L)
  let numeric := (projectFirst R_booleanCSPRightEqualityPhysicalCappedSourceProgram rawCodeBitEncoding).comp pair
  let physical := Gaussian.rawCodeToNumericProgram.comp
    ((projectSecond R_booleanCSPRightEqualityPhysicalCappedSourceProgram rawCodeBitEncoding).comp pair)
  exact numeric.fanout physical

/-- The initial program pairs the code with the numeric geometry. -/
@[simp] theorem rightEqualityPhysicalInitialProgram_run
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    (rightEqualityPhysicalInitialProgram P L).run input =
      (input.val.1, input.val.2.toNumeric) := rfl

/-- The public source-paid physical scanner carries all three final
fields. A separate recovery program consumes the count. -/
noncomputable def rightEqualityPhysicalSourceProgram
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L) :
    Program (FixedLanguageRawPlanarIncidenceSource P L)
      ((RawInstance × NumericCode) × ℕ)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P L) S_booleanCSPRightEqualityPhysicalCappedSourceProgram := by
  let initial := rightEqualityPhysicalInitialProgram P L
  let zero := constant
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P L) natBitEncoding 0
  let state := initial.fanout zero
  let cap := (rightEqualityPhysicalSourceCapProgram L).comp initial
  let raw := (projectFirst R_booleanCSPRightEqualityPhysicalCappedSourceProgram C_booleanCSPRightEqualityPhysicalCappedSourceProgram).comp initial
  let markers := rightEqualityRawMarkersProgram.comp raw
  exact (rightEqualityPhysicalCappedFoldProgram data.label.val).comp
    ((cap.fanout state).fanout markers)

set_option maxRecDepth 2048 in
/-- On a certified planar source, the public standard-TM2 output
equals the proof-carrying full scan of every literal EQ₂ occurrence. -/
theorem rightEqualityPhysicalSourceProgram_exact
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let result := rightEqualityPhysicalTrace P L data hplane
      (input, 0) (List.replicate input.val.1.constraints.length ())
    (rightEqualityPhysicalSourceProgram P L data).run input =
      ((result.1.val.1, result.1.val.2.toNumeric), result.2) := by
  change (rightEqualityPhysicalCappedFoldProgram data.label.val).run
    (((rightEqualityPhysicalSourceCapProgram L).run
      (input.val.1, input.val.2.toNumeric),
      ((input.val.1, input.val.2.toNumeric), 0)),
      rightEqualityRawMarkersProgram.run input.val.1) = _
  rw [rightEqualityPhysicalSourceCapProgram_run,
    rightEqualityRawMarkersProgram_run,
    rightEqualityPhysicalCappedFoldProgram_exact P L data hplane input,
    rightEqualityPhysicalPaidTrace_source P L data hplane input 0]

end SymPlGH.Bridge
