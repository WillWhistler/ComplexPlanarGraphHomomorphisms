module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawFold
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrintedResources
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine

/-!
# Official fixed-palette query from a raw numeric copy fold

The complete source-wide fold leaves no temporary labels. Its final
raw graph is therefore certified over the fixed palette, and the
standard-TM2 recovery machine prints an official planar
Holant query. The source's temporary-host value and free-circle
conditions remain explicit in the value bridge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Encoding
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- Reinterpret a zero-foreign certified raw host over the original
fixed palette. Its checked semantic witness is erased from the output
word; the raw graph bytes are unchanged. -/
noncomputable def RawNumericCertifiedHost.baseOfZeroForeign
    (input : RawNumericCertifiedHost P language)
    (hzero : foreignVertexCount P.palette input.val.2 = 0) :
    ClosedPalettePlaneCode P.palette := by
  let hwell := Classical.choose input.property
  let rest := Classical.choose_spec input.property
  let numbering := Classical.choose rest
  let rest' := Classical.choose_spec rest
  let semantic := Classical.choose rest'
  have hcode : semantic.code = input.val.2 :=
    Classical.choose_spec rest'
  have hzero' : foreignVertexCount P.palette semantic.code = 0 := by
    rw [hcode]
    exact hzero
  exact semantic.baseOfZeroForeign P
    (booleanDirectCopySignatures
      (input.val.1.denoteWeighted language hwell)
      (rawInstanceRowMajorNumbering language input.val.1 hwell
        numbering)) [] hzero'

/-- A certified host with no foreign vertices gives a base host whose code is the host's code. -/
theorem RawNumericCertifiedHost.baseOfZeroForeign_code
    (input : RawNumericCertifiedHost P language)
    (hzero : foreignVertexCount P.palette input.val.2 = 0) :
    (input.baseOfZeroForeign P language hzero).code = input.val.2 := by
  unfold RawNumericCertifiedHost.baseOfZeroForeign
  exact Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec input.property))

/-- The fixed-palette final host of the source-wide positive fold. -/
noncomputable def RawNumericCertifiedPositiveHost.finalBase
    (input : RawNumericCertifiedPositiveHost P language) :
    ClosedPalettePlaneCode P.palette :=
  let result := (rawNumericPositiveCopyFoldProgram P language resource
    signatureEncoding).run input
  result.val.2.baseOfZeroForeign P language
    (rawNumericPositiveCopyFoldProgram_zero P language resource
      signatureEncoding input)

noncomputable def rawStateCurrentProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericCertifiedHost P language)
      (rawNumericAnchoredHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language) := by
  let function := fun state : RawNumericAnchoredHost P language =>
    state.val.2
  let raw := projectSecond
    (rawNumericCertifiedPositiveHostBitEncoding P language)
    (rawNumericCertifiedHostBitEncoding P language)
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawCertifiedCodeProgram :
    Program (RawNumericCertifiedHost P language)
      (LabelledCode (fun _ => Bool × ℕ))
      (rawNumericCertifiedHostBitEncoding P language)
      closedLabelledRawBackedBitEncoding := by
  let function := fun input : RawNumericCertifiedHost P language =>
    input.val.2
  let raw := projectSecond RawInstance.complexityBitEncoding
    closedLabelledRawBackedBitEncoding
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- One standard TM2 emits the final fixed-palette closed code from
the physically encoded positive numeric source and temporary host. -/
noncomputable def rawNumericPositiveFinalBaseProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (ClosedPalettePlaneCode P.palette)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (closedPalettePlaneCodeBitEncoding P.palette) := by
  let function := RawNumericCertifiedPositiveHost.finalBase P language
    resource signatureEncoding
  let raw := (rawCertifiedCodeProgram P language).comp
    ((rawStateCurrentProgram P language).comp
      (rawNumericPositiveCopyFoldProgram P language resource
        signatureEncoding))
  have houtput : ∀ input,
      closedLabelledRawBackedBitEncoding.encode (raw.run input) =
        (closedPalettePlaneCodeBitEncoding P.palette).encode
          (function input) := by
    intro input
    change closedLabelledRawBackedBitEncoding.encode
      (((rawNumericPositiveCopyFoldProgram P language resource
        signatureEncoding).run input).val.2.val.2) =
      closedLabelledRawBackedBitEncoding.encode
        ((function input).code)
    dsimp only [function, RawNumericCertifiedPositiveHost.finalBase]
    rw [RawNumericCertifiedHost.baseOfZeroForeign_code]
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

noncomputable def rawClosedToChallengeCodeProgram :
    Program (ClosedPalettePlaneCode P.palette) (ClosedPaletteCode P)
      (closedPalettePlaneCodeBitEncoding P.palette)
      (closedPaletteCodeRawBackedBitEncoding P) := by
  let function := fun host : ClosedPalettePlaneCode P.palette =>
    (⟨host.code, host.plane, host.closed⟩ : ClosedPaletteCode P)
  let raw := Program.identity
    (closedPalettePlaneCodeBitEncoding P.palette)
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- The source-wide numeric fold followed by official planar-input
recovery is one fixed standard-TM2 program for the fixed weighted
language and copy resources. -/
noncomputable def rawNumericPositiveOfficialQueryProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (PlaneInput P)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    ((rawClosedToChallengeCodeProgram P).comp
      (rawNumericPositiveFinalBaseProgram P language resource
        signatureEncoding))

/-- The positive official query program computes the official query of a certified host. -/
theorem rawNumericPositiveOfficialQueryProgram_run
    (input : RawNumericCertifiedPositiveHost P language) :
    (rawNumericPositiveOfficialQueryProgram P language resource
      signatureEncoding).run input =
      (input.finalBase P language resource signatureEncoding).recoveredInput
        P := rfl

end SymPlGH.Bridge
