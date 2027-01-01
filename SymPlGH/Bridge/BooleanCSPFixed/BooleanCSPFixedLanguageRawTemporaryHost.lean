module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageDynamicCopyLookup
public import SymPlGH.Bridge.Gadget.GadgetCertifiedStepMachine
public import SymPlGH.Bridge.Gadget.GadgetSelectedSubstitutionMachine

/-!
# Raw temporary hosts over a fixed Boolean CSP language

These host packets carry the complete numeric CSP beside a raw labelled
temporary graph. Their Lean types and bit encodings do not mention the
instance-specific extended palette. A selected packet also carries a
vertex index, so one fixed standard-TM2 program can print the selected
copy replacement from the source scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Proof-free raw temporary graph paired with its complete numeric CSP. -/
abbrev RawNumericTemporaryHost :=
  RawInstance × LabelledCode (fun _ => Bool × ℕ)

/-- Proof-free raw temporary graph with a selected vertex. -/
abbrev RawNumericTemporarySelectedHost :=
  RawInstance × LabelledCode.SelectedVertexDependent
    (fun _ => Bool × ℕ)

/-- The complete source and graph both contribute their actual bytes. -/
abbrev rawNumericTemporaryHostBitEncoding :
    BitEncoding RawNumericTemporaryHost :=
  prodBitEncoding RawInstance.complexityBitEncoding
    (LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding)

/-- The complete source, graph and vertex selection contribute bytes. -/
noncomputable abbrev rawNumericTemporarySelectedHostBitEncoding :
    BitEncoding RawNumericTemporarySelectedHost :=
  prodBitEncoding RawInstance.complexityBitEncoding
    (LabelledCode.selectedVertexDependentBitEncoding
      closedVertexLabelEncoding)

private abbrev LabelBits :=
  prodBitEncoding boolBitEncoding natBitEncoding
abbrev BooleanCSPFixedLanguageRawTemporaryHost.Gadget := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPFixedLanguageRawTemporaryHost
abbrev BooleanCSPFixedLanguageRawTemporaryHost.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- The selected host's label is read from its physical labelled graph;
the source code remains present for the degree and gadget printer. -/
noncomputable def rawNumericTemporarySelectedReplacementProgram :
    Program RawNumericTemporarySelectedHost (Gadget × P.K)
      rawNumericTemporarySelectedHostBitEncoding
      (prodBitEncoding GadgetBits (valueBitEncoding P)) := by
  let source : Program _ RawInstance _ RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding)
  let request : Program _
      (LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ)) _
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding) :=
    projectSecond RawInstance.complexityBitEncoding
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding)
  exact (rawInstanceCopyDynamicLookupProgram P language resource
    signatureEncoding).comp
      (source.fanout (selectedPaletteLabelProgram.comp request))

/-- The temporary replacement program looks up the copy palette code for the label of the selected
    vertex. -/
@[simp] theorem rawNumericTemporarySelectedReplacementProgram_run
    (code : RawInstance)
    (request : LabelledCode.SelectedVertexDependent
      (fun _ => Bool × ℕ)) :
    (rawNumericTemporarySelectedReplacementProgram P language resource
      signatureEncoding).run (code, request) =
      (rawInstanceCopyDynamicLookupProgram P language resource
        signatureEncoding).run
          (code, request.code.signatureCode request.vertex) := rfl

/-- At a certified selected host for any checked source, the fixed raw
machine agrees with that source's semantic substitution table. The
certification is erased; it is used only to justify the comparison. -/
theorem rawNumericTemporarySelectedReplacementProgram_family_agrees
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (input : ForeignSelectedHost P
      (booleanDirectCopySignatures
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)) []) :
    some ((rawNumericTemporarySelectedReplacementProgram P language resource
      signatureEncoding).run (code, input.val)) =
      (((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)).lookupProgram
          P (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).run
              (input.val.code.signatureCode input.val.vertex) := by
  rw [rawNumericTemporarySelectedReplacementProgram_run]
  exact rawInstanceCopyDynamicLookupProgram_family_agrees
    P language resource signatureEncoding code hwell numbering
    (input.val.code.shape.arity input.val.vertex)
    (input.val.code.signatureCode input.val.vertex)
    (input.property.1.colorConsistent.1 input.val.vertex)
    input.property.2.2

end SymPlGH.Bridge
