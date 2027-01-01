module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyDynamicLookup
public import SymPlGH.Bridge.Gadget.GadgetSelectedSubstitutionMachine

/-!
# Source-paid selected Boolean copy substitution

A complete public incidence word remains physically present beside the
current selected extended-palette host. The selected label is read from
the host and the possibly large fixed-palette spider is printed from
the incidence word. The correctness theorem compares this dynamic
machine with the semantic fixed-palette substitution family.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPFixedCopySelectedDynamicStep.Selected :=
  LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ)
open BooleanCSPFixedCopySelectedDynamicStep
noncomputable abbrev BooleanCSPFixedCopySelectedDynamicStep.SelectedBits :=
  LabelledCode.selectedVertexDependentBitEncoding
    closedVertexLabelEncoding
abbrev BooleanCSPFixedCopySelectedDynamicStep.Gadget := LabelledCode (fun _ => Bool × ℕ)
abbrev BooleanCSPFixedCopySelectedDynamicStep.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

variable (P : Presentation 2)
    (resource : BooleanFiniteCopyResource P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- The printer reads a selected label from the current host, but pays
for its gadget from the complete original incidence source. -/
noncomputable def rawCodeCopySelectedReplacementProgram :
    Program (RawCode × Selected) (Gadget × P.K)
      (prodBitEncoding rawCodeBitEncoding SelectedBits)
      (prodBitEncoding GadgetBits (valueBitEncoding P)) := by
  let source : Program _ RawCode _ rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding SelectedBits
  let request : Program _ Selected _ SelectedBits :=
    projectSecond rawCodeBitEncoding SelectedBits
  exact (rawCodeCopyDynamicLookupProgram P resource
    signatureEncoding).comp
      (source.fanout (selectedPaletteLabelProgram.comp request))

/-- The selected replacement program looks up the copy palette code for the label of the selected
    vertex. -/
@[simp] theorem rawCodeCopySelectedReplacementProgram_run
    (source : RawCode) (request : Selected) :
    (rawCodeCopySelectedReplacementProgram P resource
      signatureEncoding).run (source, request) =
      (rawCodeCopyDynamicLookupProgram P resource
        signatureEncoding).run
          (source, request.code.signatureCode request.vertex) := rfl

/-- The selected-host machine agrees with the finite semantic lookup
on any certified host whose unchanged source word is the public CSP
incidence code. No finite table of input-dependent copy signatures is
used by this machine. -/
theorem rawCodeCopySelectedReplacementProgram_family_agrees
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)
    (input : ForeignSelectedHost P
      (booleanDirectCopySignatures problem numbering) []) :
    some ((rawCodeCopySelectedReplacementProgram P right.copy
      signatureEncoding).run
        (numbering.rawCode problem, input.val)) =
      ((right.copyFamilyPrinted P problem numbering).lookupProgram P
        (booleanDirectCopySignatures problem numbering) []).run
          (input.val.code.signatureCode input.val.vertex) := by
  rw [rawCodeCopySelectedReplacementProgram_run]
  exact rawCodeCopyDynamicLookupProgram_family_agrees P
    signatureEncoding problem numbering right
    (input.val.code.shape.arity input.val.vertex)
    (input.val.code.signatureCode input.val.vertex)
    (input.property.1.colorConsistent.1 input.val.vertex)
    input.property.2.2

noncomputable def rawCodeCopySelectedComponentsProgram :
    Program (RawCode × Selected)
      ((Selected × Gadget) × P.K)
      (prodBitEncoding rawCodeBitEncoding SelectedBits)
      (prodBitEncoding
        (prodBitEncoding SelectedBits GadgetBits)
        (valueBitEncoding P)) := by
  let selected : Program _ Selected _ SelectedBits :=
    projectSecond rawCodeBitEncoding SelectedBits
  exact (associateLeftProduct SelectedBits GadgetBits
    (valueBitEncoding P)).comp
      (selected.fanout
        (rawCodeCopySelectedReplacementProgram P resource
          signatureEncoding))

private theorem rawCodeCopySelectedComponentsProgram_run
    (source : RawCode) (request : Selected) :
    (rawCodeCopySelectedComponentsProgram P resource
      signatureEncoding).run (source, request) =
      ((request, ((rawCodeCopySelectedReplacementProgram P resource
        signatureEncoding).run (source, request)).1),
        ((rawCodeCopySelectedReplacementProgram P resource
          signatureEncoding).run (source, request)).2) := rfl

/-- The source word is part of the machine input, and its erased
certificate identifies it with the fixed CSP incidence source. The
selected host may evolve as replacements are inserted. -/
abbrev BooleanCSPPrintedSourceSelectedHost
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :=
  { pair : RawCode × ForeignSelectedHost P
      (booleanDirectCopySignatures problem numbering) [] //
    pair.1 = numbering.rawCode problem }

/-- The bit encoding of `BooleanCSPPrintedSourceSelectedHost P problem numbering`. -/
noncomputable def booleanCSPPrintedSourceSelectedHostBitEncoding
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    BitEncoding
      (BooleanCSPPrintedSourceSelectedHost P problem numbering) :=
  BitEncoding.restrict
    (prodBitEncoding rawCodeBitEncoding
      (foreignSelectedHostBitEncoding P
        (booleanDirectCopySignatures problem numbering) []))
    (fun pair => pair.1 = numbering.rawCode problem)

theorem rawCodeCopySelectedComponentsProgram_source
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)
    (input : BooleanCSPPrintedSourceSelectedHost P problem numbering) :
    (rawCodeCopySelectedComponentsProgram P right.copy
      signatureEncoding).run (input.val.1, input.val.2.val) =
      ((input.val.2.replacementData P
        (booleanDirectCopySignatures problem numbering) []
        (right.copyFamilyPrinted P problem numbering)).1.val,
        (input.val.2.replacementData P
          (booleanDirectCopySignatures problem numbering) []
          (right.copyFamilyPrinted P problem numbering)).2) := by
  have hlookup := rawCodeCopySelectedReplacementProgram_family_agrees
    P signatureEncoding problem numbering right input.val.2
  have hsemantic :=
    (right.copyFamilyPrinted P problem numbering).lookupProgram_hostReplacement
      P (booleanDirectCopySignatures problem numbering) []
      (input.val.2.toClosed P
        (booleanDirectCopySignatures problem numbering) [])
      input.val.2.val.vertex
      (input.val.2.foreign P
        (booleanDirectCopySignatures problem numbering) [])
  change
    ((right.copyFamilyPrinted P problem numbering).lookupProgram P
      (booleanDirectCopySignatures problem numbering) []).run
        (input.val.2.val.code.signatureCode input.val.2.val.vertex) =
      _ at hsemantic
  rw [hsemantic] at hlookup
  have hpair := Option.some.inj hlookup
  rw [rawCodeCopySelectedComponentsProgram_run, input.property]
  rw [hpair]
  rfl

/-- A standard polynomial-time TM2 constructs the certified
replacement component packet from the public incidence word and a
selected current host. The fixed-source equality and host certificates
change no encoded bytes. -/
noncomputable def booleanCSPPrintedSourceReplacementDataProgram
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette) :
    Program (BooleanCSPPrintedSourceSelectedHost P problem numbering)
      (LabelledCode.SelectedInsertionComponents
        (fun _ => Bool × ℕ) × P.K)
      (booleanCSPPrintedSourceSelectedHostBitEncoding P
        problem numbering)
      (prodBitEncoding
        (LabelledCode.selectedInsertionComponentsBitEncoding
          closedVertexLabelEncoding)
        (valueBitEncoding P)) := by
  let family := right.copyFamilyPrinted P problem numbering
  let function := fun input :
      BooleanCSPPrintedSourceSelectedHost P problem numbering =>
    input.val.2.replacementData P
      (booleanDirectCopySignatures problem numbering) [] family
  let raw := rawCodeCopySelectedComponentsProgram P right.copy
    signatureEncoding
  exact {
    run := function
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := fun input :
          BooleanCSPPrintedSourceSelectedHost P problem numbering =>
            (input.val.1, input.val.2.val))
        (function := function) (raw := raw.outputSize)
      · intro input
        rfl
      · intro input
        rw [rawCodeCopySelectedComponentsProgram_source
          P signatureEncoding problem numbering right input]
        rfl
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := fun input :
          BooleanCSPPrintedSourceSelectedHost P problem numbering =>
            (input.val.1, input.val.2.val))
        (function := function) (raw := raw.polytime)
      · intro input
        rfl
      · intro input
        rw [rawCodeCopySelectedComponentsProgram_source
          P signatureEncoding problem numbering right input]
        rfl }

/-- One source-paid checked insertion replaces the chosen temporary
copy label with its actual fixed-palette spider, retaining the exact
projective scalar. -/
noncomputable def booleanCSPPrintedSourceReplacementStepProgram
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette) :
    Program (BooleanCSPPrintedSourceSelectedHost P problem numbering)
      (Gadget × P.K)
      (booleanCSPPrintedSourceSelectedHostBitEncoding P
        problem numbering)
      (prodBitEncoding GadgetBits (valueBitEncoding P)) :=
  ((LabelledCode.insertFromSelectedComponentsProgramRawBacked
    closedVertexLabelEncoding).mapFirst (valueBitEncoding P)).comp
      (booleanCSPPrintedSourceReplacementDataProgram P
        signatureEncoding problem numbering right)

/-- The source-paid step computes the same code and scalar as the
semantic foreign-label replacement at the selected current host. -/
theorem booleanCSPPrintedSourceReplacementStepProgram_run
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)
    (input : BooleanCSPPrintedSourceSelectedHost P problem numbering) :
    (booleanCSPPrintedSourceReplacementStepProgram P
      signatureEncoding problem numbering right).run input =
      (((input.val.2.toClosed P
          (booleanDirectCopySignatures problem numbering) []).replaceForeign
          P (booleanDirectCopySignatures problem numbering) []
          (right.copyFamilyPrinted P problem numbering)
          input.val.2.val.vertex
          (input.val.2.foreign P
            (booleanDirectCopySignatures problem numbering) [])).code,
        ((input.val.2.toClosed P
          (booleanDirectCopySignatures problem numbering) []).replacement
          P (booleanDirectCopySignatures problem numbering) []
          (right.copyFamilyPrinted P problem numbering)
          input.val.2.val.vertex
          (input.val.2.foreign P
            (booleanDirectCopySignatures problem numbering) [])).scalar) := by
  exact foreignReplacementStepProgram_run P
    (booleanDirectCopySignatures problem numbering) []
    (right.copyFamilyPrinted P problem numbering) input.val.2

end SymPlGH.Bridge
