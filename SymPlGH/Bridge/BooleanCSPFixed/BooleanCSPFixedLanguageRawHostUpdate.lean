module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawSelectedInsertion

/-!
# Source-preserving raw temporary-host update

The selected insertion keeps the complete numeric CSP alongside the
updated raw labelled graph. Closed planarity and temporary-palette
validity are propositions attached to that raw packet. They do not
alter its encoded bytes or the underlying standard-TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPFixedLanguageRawHostUpdate.Gadget := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPFixedLanguageRawHostUpdate
abbrev BooleanCSPFixedLanguageRawHostUpdate.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- A proof-free numeric temporary host whose source is checked and
whose graph has a closed planar interpretation over its direct-copy
extension. The entire certificate is erased from the input word. -/
abbrev RawNumericCertifiedHost :=
  { packet : RawNumericTemporaryHost //
    ∃ (hwell : packet.1.WellFormed language.toIndexedArityFamily),
      ∃ numbering : BooleanCSPIncidenceCodeOrder
          (packet.1.denoteWeighted language hwell),
        ∃ semantic : ClosedPalettePlaneCode
            (P.palette.extend
              (booleanDirectCopySignatures
                (packet.1.denoteWeighted language hwell)
                (rawInstanceRowMajorNumbering
                  language packet.1 hwell numbering)) []),
          semantic.code = packet.2 }

/-- The bit encoding of `RawNumericCertifiedHost P language`. -/
noncomputable def rawNumericCertifiedHostBitEncoding :
    BitEncoding (RawNumericCertifiedHost P language) :=
  BitEncoding.restrict rawNumericTemporaryHostBitEncoding
    (fun packet =>
      ∃ (hwell : packet.1.WellFormed language.toIndexedArityFamily),
        ∃ numbering : BooleanCSPIncidenceCodeOrder
            (packet.1.denoteWeighted language hwell),
          ∃ semantic : ClosedPalettePlaneCode
              (P.palette.extend
                (booleanDirectCopySignatures
                  (packet.1.denoteWeighted language hwell)
                  (rawInstanceRowMajorNumbering
                    language packet.1 hwell numbering)) []),
            semantic.code = packet.2)

/-- Any certified semantic temporary host gives a raw numeric host
without changing the graph or source bytes. -/
def RawNumericCertifiedHost.ofSemantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (host : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) [])) :
    RawNumericCertifiedHost P language :=
  ⟨(code, host.code), ⟨hwell, numbering, host, rfl⟩⟩

/-- A certified selected packet is exactly its semantic witness's raw
source and selected graph, irrespective of erased proof choices. -/
theorem RawNumericCertifiedSelectedHost.eq_of_witness
    (input : RawNumericCertifiedSelectedHost P language)
    (hwell : input.val.1.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (input.val.1.denoteWeighted language hwell))
    (semantic : ForeignSelectedHost P
      (booleanDirectCopySignatures
        (input.val.1.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering
          language input.val.1 hwell numbering)) [])
    (hrequest : semantic.val = input.val.2) :
    input = RawNumericCertifiedSelectedHost.ofSemantic
      P language input.val.1 hwell numbering semantic := by
  apply Subtype.ext
  exact Prod.ext rfl hrequest.symm

/-- The source-wide raw step's output is a closed planar host for the
same checked numeric CSP. -/
noncomputable def RawNumericCertifiedSelectedHost.updated
    (input : RawNumericCertifiedSelectedHost P language) :
    RawNumericCertifiedHost P language := by
  let result := (rawNumericSelectedInsertionProgram P language resource
    signatureEncoding).run input
  refine ⟨(input.val.1, result.1), ?_⟩
  rcases input.property with ⟨hwell, numbering, semantic, hrequest⟩
  let problem := input.val.1.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language input.val.1 hwell numbering
  let family :=
    (resource.ofCheckedCode language P.palette input.val.1 hwell).copyFamilyPrinted
      P problem canonical
  let replacement := (semantic.toClosed P
    (booleanDirectCopySignatures problem canonical) []).replaceForeign
      P (booleanDirectCopySignatures problem canonical) [] family
      semantic.val.vertex
      (semantic.foreign P
        (booleanDirectCopySignatures problem canonical) [])
  refine ⟨hwell, numbering, replacement, ?_⟩
  have hinput := RawNumericCertifiedSelectedHost.eq_of_witness
    P language input hwell numbering semantic hrequest
  have hstep := rawNumericSelectedInsertionProgram_semantic
    P language resource signatureEncoding input.val.1 hwell numbering semantic
  rw [← hinput] at hstep
  rw [foreignReplacementStepProgram_run] at hstep
  exact (congrArg Prod.fst hstep).symm

noncomputable def rawNumericSelectedSourceProgram :
    Program (RawNumericCertifiedSelectedHost P language)
      RawInstance
      (rawNumericCertifiedSelectedHostBitEncoding P language)
      RawInstance.complexityBitEncoding :=
  (projectFirst RawInstance.complexityBitEncoding
    (LabelledCode.selectedVertexDependentBitEncoding
      closedVertexLabelEncoding)).restrictInput

noncomputable def rawNumericSelectedUpdateFieldsProgram :
    Program (RawNumericCertifiedSelectedHost P language)
      ((RawInstance × Gadget) × P.K)
      (rawNumericCertifiedSelectedHostBitEncoding P language)
      (prodBitEncoding rawNumericTemporaryHostBitEncoding
        (valueBitEncoding P)) :=
  (associateLeftProduct RawInstance.complexityBitEncoding
    GadgetBits (valueBitEncoding P)).comp
      ((rawNumericSelectedSourceProgram P language).fanout
        (rawNumericSelectedInsertionProgram P language resource
          signatureEncoding))

/-- Standard TM2 update on the invariant-carrying numeric host. The
machine writes the source again and the exact inserted graph and scalar. -/
noncomputable def rawNumericSelectedUpdateProgram :
    Program (RawNumericCertifiedSelectedHost P language)
      (RawNumericCertifiedHost P language × P.K)
      (rawNumericCertifiedSelectedHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedHostBitEncoding P language)
        (valueBitEncoding P)) := by
  let raw := rawNumericSelectedUpdateFieldsProgram P language resource
    signatureEncoding
  let function := fun input : RawNumericCertifiedSelectedHost P language =>
    (input.updated P language resource signatureEncoding,
      ((rawNumericSelectedInsertionProgram P language resource
        signatureEncoding).run input).2)
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- On a specific checked source, the raw update is exactly the
semantic closed-planar replacement with its scalar. -/
theorem rawNumericSelectedUpdateProgram_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (input : ForeignSelectedHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []) :
    (rawNumericSelectedUpdateProgram P language resource
      signatureEncoding).run
        (RawNumericCertifiedSelectedHost.ofSemantic
          P language code hwell numbering input) =
      (RawNumericCertifiedHost.ofSemantic P language code hwell numbering
        ((input.toClosed P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).replaceForeign
          P (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []
          ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
            P (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering))
          input.val.vertex
          (input.foreign P
            (booleanDirectCopySignatures
              (code.denoteWeighted language hwell)
              (rawInstanceRowMajorNumbering language code hwell numbering)) [])),
        ((input.toClosed P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).replacement
          P (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []
          ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
            P (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering))
          input.val.vertex
          (input.foreign P
            (booleanDirectCopySignatures
              (code.denoteWeighted language hwell)
              (rawInstanceRowMajorNumbering language code hwell numbering)) [])).scalar) := by
  apply Prod.ext
  · apply Subtype.ext
    have hstep := rawNumericSelectedInsertionProgram_semantic
      P language resource signatureEncoding code hwell numbering input
    rw [foreignReplacementStepProgram_run] at hstep
    exact Prod.ext rfl (congrArg Prod.fst hstep)
  · have hstep := rawNumericSelectedInsertionProgram_semantic
      P language resource signatureEncoding code hwell numbering input
    rw [foreignReplacementStepProgram_run] at hstep
    change ((rawNumericSelectedInsertionProgram P language resource
      signatureEncoding).run
        (RawNumericCertifiedSelectedHost.ofSemantic
          P language code hwell numbering input)).2 = _
    exact congrArg Prod.snd hstep

end SymPlGH.Bridge
