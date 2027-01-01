module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawValueBridge
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRightLabelsProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalCheckedPlanarIncidenceInput
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyInitialForeignCount
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyCircleFree
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalSourceNumericPipeline
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawProgram

/-!
# Physical positive source for the uniform numeric copy compiler

The encoded source contains only the numeric CSP and cyclic variable
rotation rows. Well-formedness, accepted rotation checks, and
planarity of the reconstructed map are erased certificates. Fixed
language resources determine every constraint and marker label.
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

/-- Positive accepted planar numeric CSP source. The only encoded
fields are the numeric CSP and its physical variable rotation rows. -/
abbrev FixedLanguagePhysicalPositiveSource :=
  { input : PhysicalBooleanCSPBaseIncidence //
    ∃ hwell : input.1.WellFormed language.toIndexedArityFamily,
      ∃ haccepted : physicalRawRotationValidityProgram.run input = true,
        (physicalRawAcceptedIncidenceMap language input.1 hwell
          input.2 haccepted).IsPlanar ∧
        0 < input.1.variableCount }

/-- The bit encoding of `FixedLanguagePhysicalPositiveSource P language`. -/
noncomputable def fixedLanguagePhysicalPositiveSourceBitEncoding :
    BitEncoding (FixedLanguagePhysicalPositiveSource P language) :=
  BitEncoding.restrict physicalBooleanCSPBaseIncidenceBitEncoding
    (fun input =>
      ∃ hwell : input.1.WellFormed language.toIndexedArityFamily,
        ∃ haccepted : physicalRawRotationValidityProgram.run input = true,
          (physicalRawAcceptedIncidenceMap language input.1 hwell
            input.2 haccepted).IsPlanar ∧
          0 < input.1.variableCount)

theorem FixedLanguagePhysicalPositiveSource.wellFormed
    (input : FixedLanguagePhysicalPositiveSource P language) :
    input.val.1.WellFormed language.toIndexedArityFamily :=
  Classical.choose input.property

theorem FixedLanguagePhysicalPositiveSource.accepted
    (input : FixedLanguagePhysicalPositiveSource P language) :
    physicalRawRotationValidityProgram.run input.val = true :=
  Classical.choose (Classical.choose_spec input.property)

theorem FixedLanguagePhysicalPositiveSource.planar
    (input : FixedLanguagePhysicalPositiveSource P language) :
    (physicalRawAcceptedIncidenceMap language input.val.1
      (input.wellFormed P language) input.val.2
      (input.accepted P language)).IsPlanar :=
  (Classical.choose_spec
    (Classical.choose_spec input.property)).1

private theorem FixedLanguagePhysicalPositiveSource.positive
    (input : FixedLanguagePhysicalPositiveSource P language) :
    0 < input.val.1.variableCount :=
  (Classical.choose_spec
    (Classical.choose_spec input.property)).2

/-- The semantic planar incidence embedding is reconstructed from the
accepted physical rows and erased planarity certificate. -/
noncomputable def FixedLanguagePhysicalPositiveSource.embedding
    (input : FixedLanguagePhysicalPositiveSource P language) :
    BooleanCSPPlanarIncidenceInput
      (input.val.1.denoteWeighted language (input.wellFormed P language)) :=
  physicalRawAcceptedPlanarIncidenceInput language input.val.1
    (input.wellFormed P language) input.val.2
    (input.accepted P language) (input.planar P language)

/-- The induced temporary host uses only the fixed weighted-language
resource and the physical incidence embedding. -/
noncomputable def FixedLanguagePhysicalPositiveSource.temporaryHost
    (input : FixedLanguagePhysicalPositiveSource P language) :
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

/-- The temporary host of a positive source has a foreign vertex. -/
theorem FixedLanguagePhysicalPositiveSource.temporaryHost_positive
    (input : FixedLanguagePhysicalPositiveSource P language) :
    0 < foreignVertexCount P.palette
      (input.temporaryHost P language resource).code := by
  let v : Fin input.val.1.variableCount := ⟨0, input.positive P language⟩
  exact (input.embedding P language).temporaryHost_foreignCount_pos
    P (input.val.1.denoteWeighted language
      (input.wellFormed P language))
    (resource.ofCheckedCode language P.palette input.val.1
      (input.wellFormed P language)) v

/-- The source-wide raw positive host has no semantic problem or
temporary palette in its result type. -/
noncomputable def FixedLanguagePhysicalPositiveSource.rawHost
    (input : FixedLanguagePhysicalPositiveSource P language) :
    RawNumericCertifiedPositiveHost P language :=
  RawNumericCertifiedPositiveHost.ofSemantic P language input.val.1
    (input.wellFormed P language)
    (input.embedding P language).numbering
    (input.temporaryHost P language resource)
    (input.temporaryHost_positive P language resource)

/-- The temporary host of a positive physical source has as diagram value the partition function of
    the weighted instance. -/
theorem FixedLanguagePhysicalPositiveSource.temporaryHost_value
    (input : FixedLanguagePhysicalPositiveSource P language) :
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

/-- The temporary host of a positive physical source has no closed circles. -/
theorem FixedLanguagePhysicalPositiveSource.temporaryHost_circles
    (input : FixedLanguagePhysicalPositiveSource P language) :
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

abbrev BooleanCSPFixedLanguagePhysicalPositiveInput.PhysicalBits :=
  physicalBooleanCSPBaseIncidenceBitEncoding
open BooleanCSPFixedLanguagePhysicalPositiveInput
abbrev BooleanCSPFixedLanguagePhysicalPositiveInput.RowBits :=
  listBitEncoding (listBitEncoding natBitEncoding)

/-- A fixed standard-TM2 prints the numeric temporary target from the
physical CSP and rotations. Constraint and marker labels are obtained
from the fixed weighted-language resource. -/
noncomputable def fixedLanguagePhysicalNumericTemporaryProgram :
    Program PhysicalBooleanCSPBaseIncidence NumericCode
      PhysicalBits numericCodeBitEncoding := by
  let source : Program PhysicalBooleanCSPBaseIncidence RawInstance
      PhysicalBits RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding RowBits
  let labels :=
    (booleanFixedLanguageRightLabelsProgram language P.palette
      resource).comp source
  exact (numericTemporaryTargetProgram P.palette.left.length).comp
    (physicalBooleanCSPBaseNumericProgram.fanout labels)

/-- The numeric temporary program computes the temporary numeric host. -/
@[simp] theorem fixedLanguagePhysicalNumericTemporaryProgram_run
    (input : PhysicalBooleanCSPBaseIncidence) :
    (fixedLanguagePhysicalNumericTemporaryProgram P language resource).run
      input =
    (numericTemporaryTargetProgram P.palette.left.length).run
      (physicalBooleanCSPBaseNumericProgram.run input,
        (booleanFixedLanguageRightLabelsProgram language P.palette
          resource).run input.1) := rfl

/-- On an accepted physical source the uniform numeric target printer
agrees exactly with the induced temporary target, including every
palette label and ordered repeated occurrence. -/
theorem fixedLanguagePhysicalNumericTemporaryProgram_exact
    (input : FixedLanguagePhysicalPositiveSource P language) :
    (fixedLanguagePhysicalNumericTemporaryProgram P language resource).run
      input.val =
    ((input.embedding P language).numbering.physicalTargetCode
      (input.val.1.denoteWeighted language (input.wellFormed P language))
      ((input.embedding P language).numbering.copyPortOrder
        (input.val.1.denoteWeighted language (input.wellFormed P language)))
      (P.palette.extend
        (booleanDirectCopySignatures
          (input.val.1.denoteWeighted language
            (input.wellFormed P language))
          (input.embedding P language).numbering) [])
      ((resource.ofCheckedCode language P.palette input.val.1
        (input.wellFormed P language)).direct
          (input.val.1.denoteWeighted language
            (input.wellFormed P language))
          (input.embedding P language).numbering P.palette)).toNumeric := by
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

/-- The semantic target `RawCode` has exactly the numeric table printed
from the source and fixed-language label lookup. -/
noncomputable def FixedLanguagePhysicalPositiveSource.temporaryRawCode
    (input : FixedLanguagePhysicalPositiveSource P language) : RawCode :=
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

noncomputable def fixedLanguagePhysicalTemporaryRawCodeProgram :
    Program (FixedLanguagePhysicalPositiveSource P language) RawCode
      (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
      rawCodeBitEncoding := by
  let function := FixedLanguagePhysicalPositiveSource.temporaryRawCode
    P language resource
  let raw := fixedLanguagePhysicalNumericTemporaryProgram
    P language resource
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (raw.run input.val) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [fixedLanguagePhysicalNumericTemporaryProgram_exact]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl) houtput raw.polytime }

theorem FixedLanguagePhysicalPositiveSource.temporaryRawCode_plane
    (input : FixedLanguagePhysicalPositiveSource P language) :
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

/-- The raw closed-host constructor is one source-wide standard-TM2
program. It closes the printed target code using the uniform
raw constructor, with no dynamic palette parameter in its machine. -/
noncomputable def fixedLanguagePhysicalClosedRawProgram :
    Program (FixedLanguagePhysicalPositiveSource P language)
      (LabelledCode (fun _ => Bool × ℕ))
      (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
      closedLabelledRawBackedBitEncoding := by
  let function := fun input : FixedLanguagePhysicalPositiveSource
      P language => (input.temporaryHost P language resource).code
  let raw := ClosedRawProgram.wordProgram.comp
    (fixedLanguagePhysicalTemporaryRawCodeProgram P language resource)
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

/-- The public physical source, with erased validity and planarity
certificates, prints the complete certified positive raw host. All
numeric source bytes remain present in the fold input. -/
noncomputable def fixedLanguagePhysicalPositiveHostProgram :
    Program (FixedLanguagePhysicalPositiveSource P language)
      (RawNumericCertifiedPositiveHost P language)
      (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language) := by
  let source : Program (FixedLanguagePhysicalPositiveSource P language)
      RawInstance
      (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
      RawInstance.complexityBitEncoding :=
    (projectFirst RawInstance.complexityBitEncoding RowBits).restrictInput
  let raw := source.fanout
    (fixedLanguagePhysicalClosedRawProgram P language resource)
  let function := FixedLanguagePhysicalPositiveSource.rawHost
    P language resource
  have houtput : ∀ input,
      rawNumericTemporaryHostBitEncoding.encode (raw.run input) =
        (rawNumericCertifiedPositiveHostBitEncoding P language).encode
          (function input) := by
    intro input
    rfl
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

/-- One fixed standard-TM2 compiles a checked physical positive CSP
source into an official planar fixed-palette Holant query. -/
noncomputable def fixedLanguagePhysicalPositiveOfficialQueryProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity)) :
    Program (FixedLanguagePhysicalPositiveSource P language)
      (PlaneInput P)
      (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
      (planeInputBitEncoding P) :=
  (rawNumericPositiveOfficialQueryProgram P language resource
    signatureEncoding).comp
      (fixedLanguagePhysicalPositiveHostProgram P language resource)

/-- The printed query's value is the partition function denoted by
the physically encoded numeric CSP. -/
theorem fixedLanguagePhysicalPositiveOfficialQueryProgram_value
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (input : FixedLanguagePhysicalPositiveSource P language) :
    planarHolantTarget P
      ((fixedLanguagePhysicalPositiveOfficialQueryProgram P language
        resource signatureEncoding).run input) =
      (input.val.1.denoteWeighted language
        (input.wellFormed P language)).partitionFunction := by
  change planarHolantTarget P
    ((rawNumericPositiveOfficialQueryProgram P language resource
      signatureEncoding).run
        (input.rawHost P language resource)) = _
  exact rawNumericPositiveOfficialQueryProgram_denotedValue
    P language resource signatureEncoding input.val.1
    (input.wellFormed P language)
    (input.embedding P language).numbering
    (input.temporaryHost P language resource)
    (input.temporaryHost_positive P language resource)
    (input.temporaryHost_circles P language resource)
    (input.temporaryHost_value P language resource)

end SymPlGH.Bridge
