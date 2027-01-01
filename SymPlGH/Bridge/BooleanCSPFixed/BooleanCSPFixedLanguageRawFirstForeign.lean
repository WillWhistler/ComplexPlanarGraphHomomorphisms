module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawHostUpdate
public import SymPlGH.Bridge.Gadget.GadgetForeignPresenceMachine

/-!
# First foreign vertex of a source-wide raw temporary host

The current raw graph and complete numeric CSP are encoded together.
A fixed standard-TM2 scanner reads the graph's palette labels and
chooses the first temporary copy vertex. On a checked positive host,
the same physical index gives a certified selected host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPFixedLanguageRawFirstForeign.Gadget := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPFixedLanguageRawFirstForeign
abbrev BooleanCSPFixedLanguageRawFirstForeign.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding
abbrev RawSelectionBits :=
  prodBitEncoding RawInstance.complexityBitEncoding
    (prodBitEncoding GadgetBits natBitEncoding)

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)

/-- The current checked numeric temporary host has a foreign copy
vertex. Positivity is an erased condition on its raw labelled graph. -/
abbrev RawNumericCertifiedPositiveHost :=
  { host : RawNumericCertifiedHost P language //
    0 < foreignVertexCount P.palette host.val.2 }

/-- The bit encoding of `RawNumericCertifiedPositiveHost P language`. -/
noncomputable def rawNumericCertifiedPositiveHostBitEncoding :
    BitEncoding (RawNumericCertifiedPositiveHost P language) :=
  BitEncoding.restrict (rawNumericCertifiedHostBitEncoding P language)
    (fun host => 0 < foreignVertexCount P.palette host.val.2)

/-- Read the first foreign physical vertex while retaining the entire
source and raw labelled host. The selector has no instance parameter. -/
noncomputable def rawNumericFirstForeignIndexProgram :
    Program RawNumericTemporaryHost (RawInstance × (Gadget × ℕ))
      rawNumericTemporaryHostBitEncoding RawSelectionBits := by
  let source : Program _ RawInstance _ RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding GadgetBits
  let host : Program _ Gadget _ GadgetBits :=
    projectSecond RawInstance.complexityBitEncoding GadgetBits
  let index : Program _ ℕ _ natBitEncoding :=
    (firstForeignVertexProgram P.palette).comp host
  exact source.fanout (host.fanout index)

/-- The first foreign index program finds the first foreign vertex of the host. -/
@[simp] theorem rawNumericFirstForeignIndexProgram_run
    (code : RawInstance) (host : Gadget) :
    (rawNumericFirstForeignIndexProgram P).run (code, host) =
      (code, (host, (firstForeignVertexProgram P.palette).run host)) := rfl

/-- Choose the certified selected host at the same physical index as
the raw scanner. The witness can use any valid local cyclic numbering;
all such witnesses have the same raw selected word. -/
noncomputable def RawNumericCertifiedPositiveHost.firstSelected
    (input : RawNumericCertifiedPositiveHost P language) :
    RawNumericCertifiedSelectedHost P language := by
  let hwell := Classical.choose input.val.property
  let rest := Classical.choose_spec input.val.property
  let numbering := Classical.choose rest
  let rest' := Classical.choose_spec rest
  let semantic := Classical.choose rest'
  let hcode := Classical.choose_spec rest'
  have hpositive :
      0 < foreignVertexCount P.palette semantic.code := by
    rw [hcode]
    exact input.property
  let positive : PositiveForeignHost P
      (booleanDirectCopySignatures
        (input.val.val.1.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering
          language input.val.val.1 hwell numbering)) [] :=
    ⟨semantic.code, semantic.plane, semantic.closed, hpositive⟩
  let selected := positive.firstSelected P
    (booleanDirectCopySignatures
      (input.val.val.1.denoteWeighted language hwell)
      (rawInstanceRowMajorNumbering
        language input.val.val.1 hwell numbering)) []
  exact ⟨(input.val.val.1, selected.val),
    ⟨hwell, numbering, selected, rfl⟩⟩

/-- The certified selector writes exactly the raw scanner's source,
graph and binary vertex index. Its validity witness is erased. -/
theorem RawNumericCertifiedPositiveHost.firstSelected_encode
    (input : RawNumericCertifiedPositiveHost P language) :
    rawNumericTemporarySelectedHostBitEncoding.encode
      (input.firstSelected P language).val =
    RawSelectionBits.encode
      ((rawNumericFirstForeignIndexProgram P).run input.val.val) := by
  let rest := Classical.choose_spec input.val.property
  let rest' := Classical.choose_spec rest
  let semantic := Classical.choose rest'
  have hcode : semantic.code = input.val.val.2 :=
    Classical.choose_spec rest'
  change RawSelectionBits.encode
      (input.val.val.1,
        ((input.firstSelected P language).val.2.code,
          (input.firstSelected P language).val.2.vertex.val)) =
    RawSelectionBits.encode
      (input.val.val.1,
        (input.val.val.2,
          (firstForeignVertexProgram P.palette).run input.val.val.2))
  simp only [RawNumericCertifiedPositiveHost.firstSelected,
    PositiveForeignHost.firstSelected, firstForeignVertex]
  rw [hcode]

/-- One standard TM2 converts a positive raw numeric host into its
first foreign selected packet. The source-dependent certificates are
erased, and the raw scanner pays for the selected index. -/
noncomputable def rawNumericFirstForeignSelectedProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericCertifiedSelectedHost P language)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericCertifiedSelectedHostBitEncoding P language) := by
  let function := RawNumericCertifiedPositiveHost.firstSelected
    P language
  let raw := rawNumericFirstForeignIndexProgram P
  exact {
    run := function
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := fun input :
          RawNumericCertifiedPositiveHost P language => input.val.val)
        (function := function) (raw := raw.outputSize)
      · intro input
        rfl
      · intro input
        exact (input.firstSelected_encode P language).symm
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := fun input :
          RawNumericCertifiedPositiveHost P language => input.val.val)
        (function := function) (raw := raw.polytime)
      · intro input
        rfl
      · intro input
        exact (input.firstSelected_encode P language).symm }

/-- Package a positive semantic temporary host with its complete
checked numeric source, retaining exactly the host's raw word. -/
def RawNumericCertifiedPositiveHost.ofSemantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (host : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    RawNumericCertifiedPositiveHost P language :=
  ⟨RawNumericCertifiedHost.ofSemantic
    P language code hwell numbering host, hpositive⟩

/-- The source-wide scanner chooses the same selected raw host as the
semantic first-foreign scanner on every checked positive instance. -/
theorem rawNumericFirstForeignSelectedProgram_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (host : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (rawNumericFirstForeignSelectedProgram P language).run
        (RawNumericCertifiedPositiveHost.ofSemantic
          P language code hwell numbering host hpositive) =
      RawNumericCertifiedSelectedHost.ofSemantic
        P language code hwell numbering
        (PositiveForeignHost.firstSelected P
          (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering
              language code hwell numbering)) []
          ⟨host.code, host.plane, host.closed, hpositive⟩) := by
  apply (rawNumericCertifiedSelectedHostBitEncoding P language).encode_injective
  rw [rawNumericFirstForeignSelectedProgram]
  change rawNumericTemporarySelectedHostBitEncoding.encode
      ((RawNumericCertifiedPositiveHost.ofSemantic P language code hwell
        numbering host hpositive).firstSelected P language).val = _
  rw [RawNumericCertifiedPositiveHost.firstSelected_encode]
  rfl

variable (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- A positive checked raw host undergoes one first-foreign copy
substitution while retaining the same numeric source and its erased
closed-planar invariant. This is one fixed standard-TM2 program for
the language and palette resource. -/
noncomputable def rawNumericFirstForeignUpdateProgram :
    Program (RawNumericCertifiedPositiveHost P language)
      (RawNumericCertifiedHost P language × P.K)
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (prodBitEncoding
        (rawNumericCertifiedHostBitEncoding P language)
        (valueBitEncoding P)) :=
  (rawNumericSelectedUpdateProgram P language resource
    signatureEncoding).comp
      (rawNumericFirstForeignSelectedProgram P language)

/-- On each checked positive source, the uniform first-foreign update
is the selected semantic replacement at the same
physical vertex. -/
theorem rawNumericFirstForeignUpdateProgram_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (host : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (rawNumericFirstForeignUpdateProgram P language resource
      signatureEncoding).run
        (RawNumericCertifiedPositiveHost.ofSemantic
          P language code hwell numbering host hpositive) =
      (rawNumericSelectedUpdateProgram P language resource
        signatureEncoding).run
          (RawNumericCertifiedSelectedHost.ofSemantic
            P language code hwell numbering
            (PositiveForeignHost.firstSelected P
              (booleanDirectCopySignatures
                (code.denoteWeighted language hwell)
                (rawInstanceRowMajorNumbering
                  language code hwell numbering)) []
              ⟨host.code, host.plane, host.closed, hpositive⟩)) := by
  rw [rawNumericFirstForeignUpdateProgram, Program.comp_run,
    rawNumericFirstForeignSelectedProgram_semantic]

end SymPlGH.Bridge
