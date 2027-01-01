module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawFoldCap

/-!
# Source-wide numeric temporary-copy fold

The standard TM2 fold reads the complete numeric CSP, a certified raw
temporary host, and a physical unit driver. Its fixed polynomial cap
is independent of the particular source instance and its temporary
copy palette.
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
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- One fixed standard-TM2 program executes the complete physically
driven raw copy fold over every checked numeric CSP in the fixed
weighted language. -/
noncomputable def rawNumericCopyFoldProgram :
    Program (RawNumericAnchoredHost P language × List Unit)
      (RawNumericAnchoredHost P language)
      (inputEncoding (rawNumericAnchoredHostBitEncoding P language)
        unitBitEncoding)
      (rawNumericAnchoredHostBitEncoding P language) :=
  threadedListFold
    (rawNumericAnchoredHostBitEncoding P language)
    unitBitEncoding
    (rawNumericAnchoredMarkerStepProgram P language resource
      signatureEncoding)
    (printedCopyUniformFoldCoefficient P resource.copy) 21
    (raw_numeric_copy_fold_cap P language resource signatureEncoding)

/-- The copy fold program iterates the anchored step once per marker. -/
@[simp] theorem rawNumericCopyFoldProgram_run
    (initial : RawNumericAnchoredHost P language)
    (driver : List Unit) :
    (rawNumericCopyFoldProgram P language resource
      signatureEncoding).run (initial, driver) =
      stateAfter
        (rawNumericAnchoredMarkerStepProgram P language resource
          signatureEncoding).run initial driver := rfl

/-- For any fixed checked interpretation of the initial current
graph, the source-wide TM2 fold returns exactly the semantic guarded
elimination's current graph after the same driver. -/
theorem rawNumericCopyFoldProgram_current_semantic
    (initial : RawNumericAnchoredHost P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hcurrent : initial.val.2 =
      RawNumericCertifiedHost.ofSemantic
        P language code hwell numbering current)
    (semanticAnchor : PositiveClosedPaletteHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) [])
    (driver : List Unit) :
    let problem := code.denoteWeighted language hwell
    let canonical := rawInstanceRowMajorNumbering
      language code hwell numbering
    let family :=
      (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P problem canonical
    ((rawNumericCopyFoldProgram P language resource
      signatureEncoding).run (initial, driver)).val.2 =
      RawNumericCertifiedHost.ofSemantic P language code hwell numbering
        (guardedFactorStateAfter P
          (booleanDirectCopySignatures problem canonical) [] family
          ((semanticAnchor, current), []) driver).1.2 := by
  rw [rawNumericCopyFoldProgram_run]
  exact rawNumericStateAfter_current_semantic P language resource
    signatureEncoding initial code hwell numbering current hcurrent
    semanticAnchor [] driver

/-- Duplicate the positive raw host as immutable anchor and mutable
current host, paying for both encoded copies. -/
def RawNumericCertifiedPositiveHost.initialRawState
    (input : RawNumericCertifiedPositiveHost P language) :
    RawNumericAnchoredHost P language :=
  ⟨(input, input.val), rfl⟩

noncomputable def rawPositiveToCertifiedProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericCertifiedHost P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language) := by
  let raw := Program.identity
    (rawNumericCertifiedHostBitEncoding P language)
  exact {
    run := Subtype.val
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawPositiveInitialFieldsProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericCertifiedPositiveHost P language ×
        RawNumericCertifiedHost P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedPositiveHostBitEncoding P language)
        (rawNumericCertifiedHostBitEncoding P language)) :=
  (Program.identity
    (rawNumericCertifiedPositiveHostBitEncoding P language)).fanout
      (rawPositiveToCertifiedProgram P language)

noncomputable def rawPositiveInitialStateProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericAnchoredHost P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericAnchoredHostBitEncoding P language) := by
  let function := RawNumericCertifiedPositiveHost.initialRawState P language
  let raw := rawPositiveInitialFieldsProgram P language
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawPositiveCodeProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (LabelledCode (fun _ => Bool × ℕ))
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      closedLabelledRawBackedBitEncoding := by
  let function := fun input : RawNumericCertifiedPositiveHost P language =>
    input.val.val.2
  let raw := projectSecond RawInstance.complexityBitEncoding
    closedLabelledRawBackedBitEncoding
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      (fun input : RawNumericCertifiedPositiveHost P language =>
        input.val.val) function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (fun input : RawNumericCertifiedPositiveHost P language =>
        input.val.val) function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- The physical input assembler prints one marker per foreign label
in the original raw graph. -/
noncomputable def rawNumericPositiveFoldInputProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericAnchoredHost P language × List Unit)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (inputEncoding (rawNumericAnchoredHostBitEncoding P language)
        unitBitEncoding) :=
  (rawPositiveInitialStateProgram P language).fanout
    ((foreignMarkerProgram P.palette).comp
      (rawPositiveCodeProgram P language))

/-- The positive fold input program pairs the initial raw state with the foreign markers. -/
@[simp] theorem rawNumericPositiveFoldInputProgram_run
    (input : RawNumericCertifiedPositiveHost P language) :
    (rawNumericPositiveFoldInputProgram P language).run input =
      (input.initialRawState P language,
        (foreignMarkerProgram P.palette).run input.val.val.2) := rfl

/-- The complete standard-TM2 fold takes one checked physical numeric
source and host, without a separately supplied driver or an
instance-indexed temporary palette in its program type. -/
noncomputable def rawNumericPositiveCopyFoldProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericAnchoredHost P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericAnchoredHostBitEncoding P language) :=
  (rawNumericCopyFoldProgram P language resource
    signatureEncoding).comp
      (rawNumericPositiveFoldInputProgram P language)

/-- The positive copy fold program iterates the anchored step over the foreign markers. -/
@[simp] theorem rawNumericPositiveCopyFoldProgram_run
    (input : RawNumericCertifiedPositiveHost P language) :
    (rawNumericPositiveCopyFoldProgram P language resource
      signatureEncoding).run input =
      stateAfter
        (rawNumericAnchoredMarkerStepProgram P language resource
          signatureEncoding).run
        (input.initialRawState P language)
        ((foreignMarkerProgram P.palette).run input.val.val.2) := rfl

/-- On each checked source, the complete physical raw fold has exactly
the semantic copy-elimination graph, with no instance-indexed program
or separately supplied driver. -/
theorem rawNumericPositiveCopyFoldProgram_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette current.code) :
    let canonical := rawInstanceRowMajorNumbering
      language code hwell numbering
    let family :=
      (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P (code.denoteWeighted language hwell) canonical
    ((rawNumericPositiveCopyFoldProgram P language resource
      signatureEncoding).run
        (RawNumericCertifiedPositiveHost.ofSemantic P language
          code hwell numbering current hpositive)).val.2.val.2 =
      (positiveFactorFoldOutput P
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell) canonical) []
        family ⟨current, hpositive⟩).1.2.code := by
  dsimp only
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let family :=
    (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P (code.denoteWeighted language hwell) canonical
  let input := RawNumericCertifiedPositiveHost.ofSemantic P language
    code hwell numbering current hpositive
  let anchor : PositiveClosedPaletteHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell) canonical) [] :=
    ⟨current, hpositive⟩
  have hsem := rawNumericCopyFoldProgram_current_semantic
    P language resource signatureEncoding
      (input.initialRawState P language) code hwell numbering
      current rfl anchor
      ((foreignMarkerProgram P.palette).run current.code)
  have hcode := congrArg
    (fun host : RawNumericCertifiedHost P language => host.val.2) hsem
  change ((rawNumericPositiveCopyFoldProgram P language resource
    signatureEncoding).run input).val.2.val.2 = _
  rw [rawNumericPositiveCopyFoldProgram_run]
  change (stateAfter
      (rawNumericAnchoredMarkerStepProgram P language resource
        signatureEncoding).run (input.initialRawState P language)
      ((foreignMarkerProgram P.palette).run current.code)).val.2.val.2 = _
  rw [positiveFactorFoldOutput_eq_foreignMarkerDriver]
  exact hcode

/-- The complete raw fold removes every temporary label. -/
theorem rawNumericPositiveCopyFoldProgram_zero
    (input : RawNumericCertifiedPositiveHost P language) :
    foreignVertexCount P.palette
      ((rawNumericPositiveCopyFoldProgram P language resource
        signatureEncoding).run input).val.2.val.2 = 0 := by
  rcases input.val.property with ⟨hwell, numbering, current, hcode⟩
  have hpositive : 0 < foreignVertexCount P.palette current.code := by
    rw [hcode]
    exact input.property
  have hinput : input = RawNumericCertifiedPositiveHost.ofSemantic
      P language input.val.val.1 hwell numbering current hpositive := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl hcode.symm
  rw [hinput, rawNumericPositiveCopyFoldProgram_semantic]
  exact positiveFactorFoldOutput_zero P
    (booleanDirectCopySignatures
      (input.val.val.1.denoteWeighted language hwell)
      (rawInstanceRowMajorNumbering language input.val.val.1 hwell
        numbering)) []
    ((resource.ofCheckedCode language P.palette input.val.val.1 hwell).copyFamilyPrinted
      P (input.val.val.1.denoteWeighted language hwell)
      (rawInstanceRowMajorNumbering language input.val.val.1 hwell
        numbering))
    ⟨current, hpositive⟩

end SymPlGH.Bridge
