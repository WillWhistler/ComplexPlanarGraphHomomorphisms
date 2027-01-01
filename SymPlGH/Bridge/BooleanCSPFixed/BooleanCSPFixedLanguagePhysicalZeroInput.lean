module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalPositiveInput

/-!
# Physical zero-variable Boolean CSP source

With no source variables, the direct temporary palette adds no copy
labels. The physically printed temporary target is already supported
by the fixed palette, so it can be recovered without a copy fold.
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

abbrev BooleanCSPFixedLanguagePhysicalZeroInput.PhysicalBits :=
  physicalBooleanCSPBaseIncidenceBitEncoding
open BooleanCSPFixedLanguagePhysicalZeroInput
private abbrev RowBits :=
  listBitEncoding (listBitEncoding natBitEncoding)

/-- The encoded word contains the numeric CSP and its physical
rotation rows. Checked language, accepted rotations and induced-map
planarity remain erased predicates. -/
abbrev FixedLanguagePhysicalZeroSource :=
  { input : PhysicalBooleanCSPBaseIncidence //
    ∃ hwell : input.1.WellFormed language.toIndexedArityFamily,
      ∃ haccepted : physicalRawRotationValidityProgram.run input = true,
        (physicalRawAcceptedIncidenceMap language input.1 hwell
          input.2 haccepted).IsPlanar ∧
        input.1.variableCount = 0 }

/-- The bit encoding of `FixedLanguagePhysicalZeroSource P language`. -/
noncomputable def fixedLanguagePhysicalZeroSourceBitEncoding :
    BitEncoding (FixedLanguagePhysicalZeroSource P language) :=
  BitEncoding.restrict PhysicalBits
    (fun input =>
      ∃ hwell : input.1.WellFormed language.toIndexedArityFamily,
        ∃ haccepted : physicalRawRotationValidityProgram.run input = true,
          (physicalRawAcceptedIncidenceMap language input.1 hwell
            input.2 haccepted).IsPlanar ∧
          input.1.variableCount = 0)

theorem FixedLanguagePhysicalZeroSource.wellFormed
    (input : FixedLanguagePhysicalZeroSource P language) :
    input.val.1.WellFormed language.toIndexedArityFamily :=
  Classical.choose input.property

theorem FixedLanguagePhysicalZeroSource.accepted
    (input : FixedLanguagePhysicalZeroSource P language) :
    physicalRawRotationValidityProgram.run input.val = true :=
  Classical.choose (Classical.choose_spec input.property)

theorem FixedLanguagePhysicalZeroSource.planar
    (input : FixedLanguagePhysicalZeroSource P language) :
    (physicalRawAcceptedIncidenceMap language input.val.1
      (input.wellFormed P language) input.val.2
      (input.accepted P language)).IsPlanar :=
  (Classical.choose_spec
    (Classical.choose_spec input.property)).1

private theorem FixedLanguagePhysicalZeroSource.no_variables
    (input : FixedLanguagePhysicalZeroSource P language) :
    input.val.1.variableCount = 0 :=
  (Classical.choose_spec
    (Classical.choose_spec input.property)).2

/-- The planar incidence embedding of a zero-variable source. -/
noncomputable def FixedLanguagePhysicalZeroSource.embedding
    (input : FixedLanguagePhysicalZeroSource P language) :
    BooleanCSPPlanarIncidenceInput
      (input.val.1.denoteWeighted language (input.wellFormed P language)) :=
  physicalRawAcceptedPlanarIncidenceInput language input.val.1
    (input.wellFormed P language) input.val.2
    (input.accepted P language) (input.planar P language)

/-- The direct temporary host is supported by the original palette
because no variable contributes a copy signature. -/
noncomputable def FixedLanguagePhysicalZeroSource.temporaryHost
    (input : FixedLanguagePhysicalZeroSource P language) :
    ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (input.val.1.denoteWeighted language
            (input.wellFormed P language))
          (input.embedding P language).numbering) []) :=
  let problem := input.val.1.denoteWeighted language
    (input.wellFormed P language)
  let embedding := input.embedding P language
  let right := resource.ofCheckedCode language P.palette input.val.1
    (input.wellFormed P language)
  temporaryCopyClosedHost P problem embedding right
    (embedding.numbering.markerSchedule problem)
    (embedding.temporaryCopyTargetMapMatches_induced P problem right)

/-- The temporary host of a zero source has no foreign vertex. -/
theorem FixedLanguagePhysicalZeroSource.temporaryHost_zero
    (input : FixedLanguagePhysicalZeroSource P language) :
    foreignVertexCount P.palette
      (input.temporaryHost P language resource).code = 0 := by
  have hcard : Fintype.card
      (input.val.1.denoteWeighted language
        (input.wellFormed P language)).Variable = 0 := by
    change Fintype.card (Fin input.val.1.variableCount) = 0
    simpa only [Fintype.card_fin] using input.no_variables P language
  exact temporaryHost_foreignCount_zero_of_noVariables P
    (input.val.1.denoteWeighted language
      (input.wellFormed P language))
    (input.embedding P language).numbering hcard
    (input.temporaryHost P language resource)

/-- The final closed plane code of a zero-variable source. -/
noncomputable def FixedLanguagePhysicalZeroSource.finalBase
    (input : FixedLanguagePhysicalZeroSource P language) :
    ClosedPalettePlaneCode P.palette :=
  (input.temporaryHost P language resource).baseOfZeroForeign P
    (booleanDirectCopySignatures
      (input.val.1.denoteWeighted language (input.wellFormed P language))
      (input.embedding P language).numbering) []
    (input.temporaryHost_zero P language resource)

/-- The temporary host of a zero physical source has as diagram value the partition function of the
    weighted instance. -/
theorem FixedLanguagePhysicalZeroSource.temporaryHost_value
    (input : FixedLanguagePhysicalZeroSource P language) :
    (input.temporaryHost P language resource).diagramValue =
      (input.val.1.denoteWeighted language
        (input.wellFormed P language)).partitionFunction := by
  exact temporaryCopyClosedHost_value P
    (input.val.1.denoteWeighted language (input.wellFormed P language))
    (input.embedding P language)
    (resource.ofCheckedCode language P.palette input.val.1
      (input.wellFormed P language))
    ((input.embedding P language).numbering.markerSchedule
      (input.val.1.denoteWeighted language (input.wellFormed P language)))
    ((input.embedding P language).temporaryCopyTargetMapMatches_induced P
      (input.val.1.denoteWeighted language (input.wellFormed P language))
      (resource.ofCheckedCode language P.palette input.val.1
        (input.wellFormed P language)))

/-- The temporary host of a zero physical source has no closed circles. -/
theorem FixedLanguagePhysicalZeroSource.temporaryHost_circles
    (input : FixedLanguagePhysicalZeroSource P language) :
    (input.temporaryHost P language resource).code.shape.circles = 0 :=
  temporaryCopyClosedHost_circles P
    (input.val.1.denoteWeighted language (input.wellFormed P language))
    (input.embedding P language)
    (resource.ofCheckedCode language P.palette input.val.1
      (input.wellFormed P language))
    ((input.embedding P language).numbering.markerSchedule
      (input.val.1.denoteWeighted language (input.wellFormed P language)))
    ((input.embedding P language).temporaryCopyTargetMapMatches_induced P
      (input.val.1.denoteWeighted language (input.wellFormed P language))
      (resource.ofCheckedCode language P.palette input.val.1
        (input.wellFormed P language)))

/-- The temporary raw code of a zero-variable source. -/
noncomputable def FixedLanguagePhysicalZeroSource.temporaryRawCode
    (input : FixedLanguagePhysicalZeroSource P language) : RawCode :=
  let problem := input.val.1.denoteWeighted language
    (input.wellFormed P language)
  let embedding := input.embedding P language
  let right := resource.ofCheckedCode language P.palette input.val.1
    (input.wellFormed P language)
  embedding.numbering.physicalTargetCode problem
    (embedding.numbering.copyPortOrder problem)
    (P.palette.extend
      (booleanDirectCopySignatures problem embedding.numbering) [])
    (right.direct problem embedding.numbering P.palette)

theorem fixedLanguagePhysicalNumericTemporaryProgram_exact_zero
    (input : FixedLanguagePhysicalZeroSource P language) :
    (fixedLanguagePhysicalNumericTemporaryProgram P language resource).run
      input.val =
    (input.temporaryRawCode P language resource).toNumeric := by
  let code := input.val.1
  let rows := input.val.2
  let hwell := input.wellFormed P language
  let haccepted := input.accepted P language
  let problem := code.denoteWeighted language hwell
  let embedding := input.embedding P language
  let numbering := embedding.numbering
  let right := resource.ofCheckedCode language P.palette code hwell
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    language code hwell rows).mp haccepted
  let typed := valid.to_typed _ _ _ _
  have hmatch : PhysicalBooleanCSPBaseIncidence.Matches
      problem numbering (code, rows) := by
    refine {
      edgeCount := rawInstance_scopeEntryCount_eq_baseEdgeCount
        language code hwell numbering
      variableRows := ?_
      constraintRows := ?_ }
    · exact (typed.numbering_leftNumericRows problem
        (rawInstanceCanonicalVariableIndex language code hwell)
        (rawInstanceCanonicalOccurrenceIndex language code hwell)
        rows (rawInstanceCanonicalConstraintIndex language code hwell)).symm
    · have hright := rawInstanceRowMajorNumbering_constraintRows
        language code hwell numbering
      have heq :
          ((rawInstanceRowMajorNumbering language code hwell numbering).rawCode
            problem).right = (numbering.rawCode problem).right := rfl
      rw [heq] at hright
      exact hright
  rw [fixedLanguagePhysicalNumericTemporaryProgram_run]
  have hbase := physicalBooleanCSPBaseNumericProgram_exact P problem
    embedding (code, rows) hmatch
  rw [hbase]
  have hlabels := booleanFixedLanguageRightLabelsProgram_rowMajor
    language P.palette resource code hwell numbering
  have hnumbering : rawInstanceRowMajorNumbering
      language code hwell numbering = numbering := rfl
  rw [hnumbering] at hlabels
  rw [hlabels]
  exact numericTemporaryTargetProgram_induced P problem numbering right

noncomputable def fixedLanguagePhysicalZeroTemporaryRawCodeProgram :
    Program (FixedLanguagePhysicalZeroSource P language) RawCode
      (fixedLanguagePhysicalZeroSourceBitEncoding P language)
      rawCodeBitEncoding := by
  let function := FixedLanguagePhysicalZeroSource.temporaryRawCode
    P language resource
  let raw := fixedLanguagePhysicalNumericTemporaryProgram
    P language resource
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (raw.run input.val) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [fixedLanguagePhysicalNumericTemporaryProgram_exact_zero]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl) houtput raw.polytime }

theorem FixedLanguagePhysicalZeroSource.temporaryRawCode_plane
    (input : FixedLanguagePhysicalZeroSource P language) :
    input.temporaryRawCode P language resource =
      (temporaryCopyPlaneInput P
        (input.val.1.denoteWeighted language (input.wellFormed P language))
        (input.embedding P language)
        (resource.ofCheckedCode language P.palette input.val.1
          (input.wellFormed P language))
        ((input.embedding P language).numbering.markerSchedule
          (input.val.1.denoteWeighted language
            (input.wellFormed P language)))
        ((input.embedding P language).temporaryCopyTargetMapMatches_induced P
          (input.val.1.denoteWeighted language
            (input.wellFormed P language))
          (resource.ofCheckedCode language P.palette input.val.1
            (input.wellFormed P language)))).val := rfl

noncomputable def fixedLanguagePhysicalZeroClosedRawProgram :
    Program (FixedLanguagePhysicalZeroSource P language)
      (LabelledCode (fun _ => Bool × ℕ))
      (fixedLanguagePhysicalZeroSourceBitEncoding P language)
      closedLabelledRawBackedBitEncoding := by
  let function := fun input : FixedLanguagePhysicalZeroSource
      P language => (input.temporaryHost P language resource).code
  let raw := ClosedRawProgram.wordProgram.comp
    (fixedLanguagePhysicalZeroTemporaryRawCodeProgram P language resource)
  have houtput : ∀ input,
      bitstringEncoding.encode (raw.run input) =
        closedLabelledRawBackedBitEncoding.encode (function input) := by
    intro input
    let problem := input.val.1.denoteWeighted language
      (input.wellFormed P language)
    let embedding := input.embedding P language
    let right := resource.ofCheckedCode language P.palette input.val.1
      (input.wellFormed P language)
    let plane := temporaryCopyPlaneInput P problem embedding right
      (embedding.numbering.markerSchedule problem)
      (embedding.temporaryCopyTargetMapMatches_induced P problem right)
    change ClosedRawProgram.candidateWord
      (input.temporaryRawCode P language resource) =
      closedLabelledRawBackedBitEncoding.encode
        (input.temporaryHost P language resource).code
    rw [input.temporaryRawCode_plane P language resource]
    rw [ClosedRawProgram.candidateWord_eq_closedRawBackedLabelledWord
      plane.val plane.property.1.2.2.1 plane.property.1.2.2.2]
    exact closedRawBackedLabelledWord_planeInput
      (P.extend (booleanDirectCopySignatures problem embedding.numbering) [])
      plane
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

/-- In the zero-variable branch, the closed temporary host already
has only fixed-palette labels. Its physical code is unchanged. -/
noncomputable def fixedLanguagePhysicalZeroFinalBaseProgram :
    Program (FixedLanguagePhysicalZeroSource P language)
      (ClosedPalettePlaneCode P.palette)
      (fixedLanguagePhysicalZeroSourceBitEncoding P language)
      (closedPalettePlaneCodeBitEncoding P.palette) := by
  let function := FixedLanguagePhysicalZeroSource.finalBase
    P language resource
  let raw := fixedLanguagePhysicalZeroClosedRawProgram P language resource
  have houtput : ∀ input,
      closedLabelledRawBackedBitEncoding.encode (raw.run input) =
        (closedPalettePlaneCodeBitEncoding P.palette).encode
          (function input) := by
    intro input
    change closedLabelledRawBackedBitEncoding.encode
      (input.temporaryHost P language resource).code =
      closedLabelledRawBackedBitEncoding.encode
        (input.finalBase P language resource).code
    rfl
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

noncomputable def zeroClosedToChallengeCodeProgram :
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

/-- Standard-TM2 fixed-palette query writer for a checked physical
zero-variable CSP source. -/
noncomputable def fixedLanguagePhysicalZeroOfficialQueryProgram :
    Program (FixedLanguagePhysicalZeroSource P language)
      (PlaneInput P)
      (fixedLanguagePhysicalZeroSourceBitEncoding P language)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    ((zeroClosedToChallengeCodeProgram P).comp
      (fixedLanguagePhysicalZeroFinalBaseProgram P language resource))

/-- The zero official query program returns the recovered plane input of the final base. -/
theorem fixedLanguagePhysicalZeroOfficialQueryProgram_run
    (input : FixedLanguagePhysicalZeroSource P language) :
    (fixedLanguagePhysicalZeroOfficialQueryProgram P language
      resource).run input =
      (input.finalBase P language resource).recoveredInput P := rfl

/-- The zero-variable branch preserves the partition function of the
physically encoded numeric CSP, including nullary constraints. -/
theorem fixedLanguagePhysicalZeroOfficialQueryProgram_value
    (input : FixedLanguagePhysicalZeroSource P language) :
    planarHolantTarget P
      ((fixedLanguagePhysicalZeroOfficialQueryProgram P language
        resource).run input) =
      (input.val.1.denoteWeighted language
        (input.wellFormed P language)).partitionFunction := by
  let host := input.temporaryHost P language resource
  let final := input.finalBase P language resource
  have hbase := host.baseOfZeroForeign_diagramValue P
    (booleanDirectCopySignatures
      (input.val.1.denoteWeighted language (input.wellFormed P language))
      (input.embedding P language).numbering) []
    (input.temporaryHost_zero P language resource)
  have hcircles : final.code.shape.circles = 0 :=
    input.temporaryHost_circles P language resource
  have hrecover := final.diagramValue_eq_recoveredInput P
  rw [hcircles, pow_zero, one_mul] at hrecover
  rw [fixedLanguagePhysicalZeroOfficialQueryProgram_run]
  exact hrecover.symm.trans
    (hbase.trans (input.temporaryHost_value P language resource))

end SymPlGH.Bridge
