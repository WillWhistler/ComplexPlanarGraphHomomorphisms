module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawTemporaryHost

/-!
# Source-wide raw insertion of one temporary Boolean copy label

The input carries a complete numeric CSP source and a selected raw
temporary graph. An erased certificate identifies the graph with a
closed planar host for the source's temporary copy palette. A single
standard-TM2 program prints the selected actual copy spider, inserts
it, and returns the raw graph and scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPFixedLanguageRawSelectedInsertion.Selected :=
  LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ)
open BooleanCSPFixedLanguageRawSelectedInsertion
noncomputable abbrev BooleanCSPFixedLanguageRawSelectedInsertion.SelectedBits :=
  LabelledCode.selectedVertexDependentBitEncoding
    closedVertexLabelEncoding
abbrev BooleanCSPFixedLanguageRawSelectedInsertion.Gadget := LabelledCode (fun _ => Bool × ℕ)
abbrev BooleanCSPFixedLanguageRawSelectedInsertion.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding
noncomputable abbrev BooleanCSPFixedLanguageRawSelectedInsertion.PacketBits :=
  rawNumericTemporarySelectedHostBitEncoding

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- The source-dependent host validity resides only in the proposition.
The machine input type and its bytes are uniform over all checked
numeric CSP instances of the fixed language. -/
abbrev RawNumericCertifiedSelectedHost :=
  { packet : RawNumericTemporarySelectedHost //
    ∃ (hwell : packet.1.WellFormed language.toIndexedArityFamily),
      ∃ numbering : BooleanCSPIncidenceCodeOrder
          (packet.1.denoteWeighted language hwell),
        ∃ semantic : ForeignSelectedHost P
            (booleanDirectCopySignatures
              (packet.1.denoteWeighted language hwell)
              (rawInstanceRowMajorNumbering
                language packet.1 hwell numbering)) [],
          semantic.val = packet.2 }

/-- Certification contributes no input bits. -/
noncomputable def rawNumericCertifiedSelectedHostBitEncoding :
    BitEncoding (RawNumericCertifiedSelectedHost P language) :=
  BitEncoding.restrict PacketBits
    (fun packet =>
      ∃ (hwell : packet.1.WellFormed language.toIndexedArityFamily),
        ∃ numbering : BooleanCSPIncidenceCodeOrder
            (packet.1.denoteWeighted language hwell),
          ∃ semantic : ForeignSelectedHost P
              (booleanDirectCopySignatures
                (packet.1.denoteWeighted language hwell)
                (rawInstanceRowMajorNumbering
                  language packet.1 hwell numbering)) [],
            semantic.val = packet.2)

/-- Pair a checked source with one of its certified selected temporary
hosts. Its encoded word is the raw numeric packet's word. -/
def RawNumericCertifiedSelectedHost.ofSemantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (input : ForeignSelectedHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []) :
    RawNumericCertifiedSelectedHost P language :=
  ⟨(code, input.val), ⟨hwell, numbering, input, rfl⟩⟩

/-- The selected raw host and source-paid replacement code form the
physical insertion packet. The scalar remains a separate field. -/
noncomputable def rawNumericSelectedComponentsProgram :
    Program RawNumericTemporarySelectedHost
      ((Selected × Gadget) × P.K)
      PacketBits
      (prodBitEncoding
        (prodBitEncoding SelectedBits GadgetBits)
        (valueBitEncoding P)) := by
  let selected : Program _ Selected _ SelectedBits :=
    projectSecond RawInstance.complexityBitEncoding SelectedBits
  exact (associateLeftProduct SelectedBits GadgetBits
    (valueBitEncoding P)).comp
      (selected.fanout
        (rawNumericTemporarySelectedReplacementProgram P language resource
          signatureEncoding))

/-- The selected components program computes the components for the selected insertion. -/
@[simp] theorem rawNumericSelectedComponentsProgram_run
    (code : RawInstance) (request : Selected) :
    (rawNumericSelectedComponentsProgram P language resource
      signatureEncoding).run (code, request) =
      ((request, ((rawNumericTemporarySelectedReplacementProgram P language
        resource signatureEncoding).run (code, request)).1),
        ((rawNumericTemporarySelectedReplacementProgram P language resource
          signatureEncoding).run (code, request)).2) := rfl

private theorem rawNumericSelectedComponentsProgram_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (input : ForeignSelectedHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []) :
    (rawNumericSelectedComponentsProgram P language resource
      signatureEncoding).run (code, input.val) =
      ((input.replacementData P
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []
        ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
          P (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering))).1.val,
        (input.replacementData P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []
          ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
            P (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering))).2) := by
  let problem := code.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let family :=
    (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P problem canonical
  have hlookup :=
    rawNumericTemporarySelectedReplacementProgram_family_agrees
      P language resource signatureEncoding code hwell numbering input
  have hsemantic := family.lookupProgram_hostReplacement
    P (booleanDirectCopySignatures problem canonical) []
    (input.toClosed P
      (booleanDirectCopySignatures problem canonical) [])
    input.val.vertex
    (input.foreign P
      (booleanDirectCopySignatures problem canonical) [])
  change (family.lookupProgram P
      (booleanDirectCopySignatures problem canonical) []).run
      (input.val.code.signatureCode input.val.vertex) = _ at hsemantic
  rw [hsemantic] at hlookup
  have hpair := Option.some.inj hlookup
  rw [rawNumericSelectedComponentsProgram_run, hpair]
  rfl

theorem rawNumericSelectedComponentsProgram_valid
    (input : RawNumericCertifiedSelectedHost P language) :
    let packet := (rawNumericSelectedComponentsProgram P language resource
      signatureEncoding).run input.val
    packet.1.2.shape.WellFormed ∧
      packet.1.2.shape.boundaryCount =
        packet.1.1.code.shape.arity packet.1.1.vertex := by
  rcases input with ⟨⟨code, request⟩,
    ⟨hwell, numbering, semantic, hrequest⟩⟩
  change semantic.val = request at hrequest
  have hsem := rawNumericSelectedComponentsProgram_semantic
    P language resource signatureEncoding code hwell numbering semantic
  have hvalid :
      let packet := (rawNumericSelectedComponentsProgram P language resource
        signatureEncoding).run (code, semantic.val)
      packet.1.2.shape.WellFormed ∧
        packet.1.2.shape.boundaryCount =
          packet.1.1.code.shape.arity packet.1.1.vertex := by
    rw [hsem]
    exact (semantic.replacementData P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []
      ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering))).1.property
  rw [hrequest] at hvalid
  exact hvalid

/-- Package the raw component word with its erased shape proof. The
standard TM2 is the preceding source-paid component program. -/
noncomputable def rawNumericSelectedCheckedComponentsProgram :
    Program (RawNumericCertifiedSelectedHost P language)
      (LabelledCode.SelectedInsertionComponents
        (fun _ => Bool × ℕ) × P.K)
      (rawNumericCertifiedSelectedHostBitEncoding P language)
      (prodBitEncoding
        (LabelledCode.selectedInsertionComponentsBitEncoding
          closedVertexLabelEncoding)
        (valueBitEncoding P)) := by
  let raw := rawNumericSelectedComponentsProgram P language resource
    signatureEncoding
  let function : RawNumericCertifiedSelectedHost P language →
      LabelledCode.SelectedInsertionComponents
        (fun _ => Bool × ℕ) × P.K :=
    fun input =>
    (⟨(raw.run input.val).1,
        rawNumericSelectedComponentsProgram_valid P language resource
          signatureEncoding input⟩,
      (raw.run input.val).2)
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- A single source-paid standard-TM2 insertion program on the
proof-erased numeric selected host. -/
noncomputable def rawNumericSelectedInsertionProgram :
    Program (RawNumericCertifiedSelectedHost P language)
      (Gadget × P.K)
      (rawNumericCertifiedSelectedHostBitEncoding P language)
      (prodBitEncoding GadgetBits (valueBitEncoding P)) :=
  ((LabelledCode.insertFromSelectedComponentsProgramRawBacked
    closedVertexLabelEncoding).mapFirst (valueBitEncoding P)).comp
      (rawNumericSelectedCheckedComponentsProgram P language resource
        signatureEncoding)

/-- The one source-wide raw step has the semantic replacement's exact
code and scalar for every checked source and selected host. -/
theorem rawNumericSelectedInsertionProgram_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (input : ForeignSelectedHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []) :
    (rawNumericSelectedInsertionProgram P language resource
      signatureEncoding).run
        (RawNumericCertifiedSelectedHost.ofSemantic
          P language code hwell numbering input) =
      (foreignReplacementStepProgram P
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []
        ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
          P (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering))).run
            input := by
  let problem := code.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let family :=
    (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P problem canonical
  change
    ((LabelledCode.insertFromSelectedComponentsProgramRawBacked
      closedVertexLabelEncoding).mapFirst (valueBitEncoding P)).run
        ((rawNumericSelectedCheckedComponentsProgram P language resource
          signatureEncoding).run
            (RawNumericCertifiedSelectedHost.ofSemantic
              P language code hwell numbering input)) =
      ((LabelledCode.insertFromSelectedComponentsProgramRawBacked
        closedVertexLabelEncoding).mapFirst (valueBitEncoding P)).run
          (input.replacementData P
            (booleanDirectCopySignatures problem canonical) [] family)
  have hcomponents := rawNumericSelectedComponentsProgram_semantic
    P language resource signatureEncoding code hwell numbering input
  have hchecked :
      (rawNumericSelectedCheckedComponentsProgram P language resource
        signatureEncoding).run
          (RawNumericCertifiedSelectedHost.ofSemantic
            P language code hwell numbering input) =
        input.replacementData P
          (booleanDirectCopySignatures problem canonical) [] family := by
    apply Prod.ext
    · apply Subtype.ext
      change ((rawNumericSelectedComponentsProgram P language resource
        signatureEncoding).run (code, input.val)).1 =
        (input.replacementData P
          (booleanDirectCopySignatures problem canonical) [] family).1.val
      exact congrArg Prod.fst hcomponents
    · change ((rawNumericSelectedComponentsProgram P language resource
        signatureEncoding).run (code, input.val)).2 =
        (input.replacementData P
          (booleanDirectCopySignatures problem canonical) [] family).2
      exact congrArg Prod.snd hcomponents
  rw [hchecked]

end SymPlGH.Bridge
