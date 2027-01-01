module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawFirstForeign
public import SymPlGH.Bridge.Gadget.GadgetGuardedStepMachine
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total guarded raw temporary-copy update

The state retains a checked positive anchor and a current checked raw
host for the same numeric CSP. A physical foreign-label test chooses
the first-foreign insertion when the current host is positive and the
idle pair `(current, 1)` otherwise. The anchor supplies a valid input
to the insertion circuit in the idle case.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPFixedLanguageRawGuardedStep.Gadget := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPFixedLanguageRawGuardedStep
abbrev BooleanCSPFixedLanguageRawGuardedStep.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- The anchor and current host belong to the same encoded numeric CSP.
Their geometric witnesses need not be the same. -/
abbrev RawNumericAnchoredHost :=
  { pair : RawNumericCertifiedPositiveHost P language ×
      RawNumericCertifiedHost P language //
    pair.1.val.val.1 = pair.2.val.1 }

/-- The bit encoding of `RawNumericAnchoredHost P language`. -/
noncomputable def rawNumericAnchoredHostBitEncoding :
    BitEncoding (RawNumericAnchoredHost P language) :=
  BitEncoding.restrict
    (prodBitEncoding
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language))
    (fun pair => pair.1.val.val.1 = pair.2.val.1)

/-- The current host supplies the positive branch when it has a
foreign vertex; otherwise the fixed anchor supplies it. -/
noncomputable def RawNumericAnchoredHost.choosePositive
    (input : RawNumericAnchoredHost P language) :
    RawNumericCertifiedPositiveHost P language := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2
  · exact ⟨input.val.2, hpositive⟩
  · exact input.val.1

/-- Semantic total update on the proof-erased raw state. -/
noncomputable def RawNumericAnchoredHost.guardedStep
    (input : RawNumericAnchoredHost P language) :
    RawNumericCertifiedHost P language × P.K :=
  if hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2 then
    (rawNumericFirstForeignUpdateProgram P language resource
      signatureEncoding).run ⟨input.val.2, hpositive⟩
  else (input.val.2, 1)

/-- For an anchored host with a foreign vertex, the guarded step runs the first foreign update
    program. -/
@[simp] theorem RawNumericAnchoredHost.guardedStep_positive
    (input : RawNumericAnchoredHost P language)
    (hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2) :
    input.guardedStep P language resource signatureEncoding =
      (rawNumericFirstForeignUpdateProgram P language resource
        signatureEncoding).run ⟨input.val.2, hpositive⟩ := by
  simp [RawNumericAnchoredHost.guardedStep, hpositive]

/-- When the host has no foreign vertex, the guarded step returns the host unchanged with
    multiplier one. -/
@[simp] theorem RawNumericAnchoredHost.guardedStep_zero
    (input : RawNumericAnchoredHost P language)
    (hzero :
      foreignVertexCount P.palette input.val.2.val.2 = 0) :
    input.guardedStep P language resource signatureEncoding =
      (input.val.2, 1) := by
  simp [RawNumericAnchoredHost.guardedStep, hzero]

noncomputable def rawNumericAnchoredAnchorProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedPositiveHost P language)
      (rawNumericAnchoredHostBitEncoding P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language) :=
  (projectFirst
    (rawNumericCertifiedPositiveHostBitEncoding P language)
    (rawNumericCertifiedHostBitEncoding P language)).restrictInput

noncomputable def rawNumericAnchoredCurrentProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language)
      (rawNumericAnchoredHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language) :=
  (projectSecond
    (rawNumericCertifiedPositiveHostBitEncoding P language)
    (rawNumericCertifiedHostBitEncoding P language)).restrictInput

noncomputable def rawNumericCertifiedHostGraphProgram :
    Program (RawNumericCertifiedHost P language) Gadget
      (rawNumericCertifiedHostBitEncoding P language) GadgetBits :=
  (projectSecond RawInstance.complexityBitEncoding GadgetBits).restrictInput

noncomputable def rawNumericAnchoredForeignProgram :
    Program (RawNumericAnchoredHost P language) Bool
      (rawNumericAnchoredHostBitEncoding P language)
      boolBitEncoding :=
  (foreignPresentProgram P.palette).comp
    ((rawNumericCertifiedHostGraphProgram P language).comp
      (rawNumericAnchoredCurrentProgram P language))

@[simp] theorem rawNumericAnchoredForeignProgram_run
    (input : RawNumericAnchoredHost P language) :
    (rawNumericAnchoredForeignProgram P language).run input =
      decide (0 < foreignVertexCount P.palette input.val.2.val.2) := by
  change (foreignPresentProgram P.palette).run input.val.2.val.2 = _
  exact foreignPresentProgram_run P.palette _

/-- Forget the positive proof with identical encoded bytes. -/
noncomputable def rawNumericPositiveToHostProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericCertifiedHost P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language) := by
  let function : RawNumericCertifiedPositiveHost P language →
      RawNumericCertifiedHost P language := Subtype.val
  let raw := Program.identity
    (rawNumericCertifiedHostBitEncoding P language)
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawNumericChoosePositiveFieldsProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language)
      (rawNumericAnchoredHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language) :=
  (selectByBool (rawNumericCertifiedHostBitEncoding P language)).comp
    ((rawNumericAnchoredForeignProgram P language).fanout
      ((rawNumericAnchoredCurrentProgram P language).fanout
        ((rawNumericPositiveToHostProgram P language).comp
          (rawNumericAnchoredAnchorProgram P language))))

theorem rawNumericChoosePositiveFieldsProgram_run
    (input : RawNumericAnchoredHost P language) :
    (rawNumericChoosePositiveFieldsProgram P language).run input =
      if 0 < foreignVertexCount P.palette input.val.2.val.2 then
        input.val.2 else input.val.1.val := by
  change
    (if (rawNumericAnchoredForeignProgram P language).run input then
      input.val.2 else input.val.1.val) = _
  rw [rawNumericAnchoredForeignProgram_run]
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2
  · simp [hpositive]
  · simp [hpositive]

/-- Select a positive raw host at standard-TM2 cost. The current host
is selected when it has a foreign label; the anchor handles the idle
case without fabricating a temporary copy vertex. -/
noncomputable def rawNumericChoosePositiveProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedPositiveHost P language)
      (rawNumericAnchoredHostBitEncoding P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language) := by
  let function := RawNumericAnchoredHost.choosePositive P language
  let raw := rawNumericChoosePositiveFieldsProgram P language
  have houtput : ∀ input,
      (rawNumericCertifiedHostBitEncoding P language).encode
        (raw.run input) =
      (rawNumericCertifiedPositiveHostBitEncoding P language).encode
        (function input) := by
    intro input
    rw [rawNumericChoosePositiveFieldsProgram_run]
    by_cases hpositive :
        0 < foreignVertexCount P.palette input.val.2.val.2
    · simp only [ite_eq_left hpositive]
      change (rawNumericCertifiedHostBitEncoding P language).encode
          input.val.2 =
        (rawNumericCertifiedPositiveHostBitEncoding P language).encode
          (input.choosePositive P language)
      rw [RawNumericAnchoredHost.choosePositive]
      simp [hpositive]
      rfl
    · simp only [ite_eq_right hpositive]
      change (rawNumericCertifiedHostBitEncoding P language).encode
          input.val.1.val =
        (rawNumericCertifiedPositiveHostBitEncoding P language).encode
          (input.choosePositive P language)
      rw [RawNumericAnchoredHost.choosePositive]
      simp [hpositive]
      rfl
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

noncomputable def rawNumericGuardedPositiveBranchProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language × P.K)
      (rawNumericAnchoredHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedHostBitEncoding P language)
        (valueBitEncoding P)) :=
  (rawNumericFirstForeignUpdateProgram P language resource
    signatureEncoding).comp
      (rawNumericChoosePositiveProgram P language)

noncomputable def rawNumericGuardedIdleBranchProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language × P.K)
      (rawNumericAnchoredHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedHostBitEncoding P language)
        (valueBitEncoding P)) :=
  (rawNumericAnchoredCurrentProgram P language).fanout
    (constant (rawNumericAnchoredHostBitEncoding P language)
      (valueBitEncoding P) 1)

noncomputable def rawNumericGuardedFieldsProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language × P.K)
      (rawNumericAnchoredHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedHostBitEncoding P language)
        (valueBitEncoding P)) :=
  (selectByBool
    (prodBitEncoding
      (rawNumericCertifiedHostBitEncoding P language)
      (valueBitEncoding P))).comp
    ((rawNumericAnchoredForeignProgram P language).fanout
      ((rawNumericGuardedPositiveBranchProgram P language resource
        signatureEncoding).fanout
        (rawNumericGuardedIdleBranchProgram P language)))

theorem rawNumericGuardedFieldsProgram_run
    (input : RawNumericAnchoredHost P language) :
    (rawNumericGuardedFieldsProgram P language resource
      signatureEncoding).run input =
      input.guardedStep P language resource signatureEncoding := by
  change
    (if (rawNumericAnchoredForeignProgram P language).run input then
      (rawNumericFirstForeignUpdateProgram P language resource
        signatureEncoding).run
          ((rawNumericChoosePositiveProgram P language).run input)
    else (input.val.2, 1)) = _
  rw [rawNumericAnchoredForeignProgram_run]
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2
  · simp only [decide_eq_true_eq, ite_eq_left hpositive]
    change (rawNumericFirstForeignUpdateProgram P language resource
        signatureEncoding).run
          (input.choosePositive P language) =
      input.guardedStep P language resource signatureEncoding
    rw [RawNumericAnchoredHost.choosePositive]
    simp [hpositive, RawNumericAnchoredHost.guardedStep]
  · simp only [decide_eq_true_eq, ite_eq_right hpositive]
    simp [RawNumericAnchoredHost.guardedStep, hpositive]

/-- Total source-wide standard-TM2 raw copy update. Its semantic
function is the guarded step, with unit scalar and unchanged current
host after all temporary labels have been removed. -/
noncomputable def rawNumericGuardedStepProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language × P.K)
      (rawNumericAnchoredHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedHostBitEncoding P language)
        (valueBitEncoding P)) :=
  (rawNumericGuardedFieldsProgram P language resource
    signatureEncoding).transport
      (RawNumericAnchoredHost.guardedStep P language resource
        signatureEncoding)
      (rawNumericGuardedFieldsProgram_run P language resource
        signatureEncoding)

/-- The guarded step program computes the guarded step of an anchored host. -/
@[simp] theorem rawNumericGuardedStepProgram_run
    (input : RawNumericAnchoredHost P language) :
    (rawNumericGuardedStepProgram P language resource
      signatureEncoding).run input =
      input.guardedStep P language resource signatureEncoding := rfl

/-- Pair a positive anchor and current semantic host over the same
checked numeric CSP. Both host words and both source copies are paid. -/
def RawNumericAnchoredHost.ofSemantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (anchor : PositiveClosedPaletteHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) [])
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) [])) :
    RawNumericAnchoredHost P language :=
  ⟨(RawNumericCertifiedPositiveHost.ofSemantic
      P language code hwell numbering anchor.val anchor.property,
    RawNumericCertifiedHost.ofSemantic
      P language code hwell numbering current), rfl⟩

end SymPlGH.Bridge
