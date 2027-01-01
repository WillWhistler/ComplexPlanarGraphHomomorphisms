module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyDynamicLookup
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRightResource
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalBaseIncidencePrinter

/-!
# Dynamic copy lookup from one fixed Boolean CSP language

The program reads the complete dimension-witnessed numeric CSP and a
temporary label. It computes the selected variable's occurrence degree
from the physical scopes and prints an actual gadget over the fixed
palette. The language, palette, and three copy resources are constants
of this one machine; the source instance is not a type parameter.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Label_booleanCSPFixedLanguageDynamicCopyLookup := Bool × ℕ
abbrev BooleanCSPFixedLanguageDynamicCopyLookup.LabelBits :=
  prodBitEncoding boolBitEncoding natBitEncoding
open BooleanCSPFixedLanguageDynamicCopyLookup
abbrev BooleanCSPFixedLanguageDynamicCopyLookup.InputBits :=
  prodBitEncoding RawInstance.complexityBitEncoding LabelBits
abbrev BooleanCSPFixedLanguageDynamicCopyLookup.Gadget := LabelledCode (fun _ => Bool × ℕ)
abbrev BooleanCSPFixedLanguageDynamicCopyLookup.GadgetBits :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- One fixed standard-TM2 program for every source instance over the
language. The complete numeric CSP word pays for computing and printing
an arbitrarily large copy spider. The default branch only handles labels
outside the source's temporary-copy interval. -/
noncomputable def rawInstanceCopyDynamicLookupProgram :
    Program (RawInstance × Label_booleanCSPFixedLanguageDynamicCopyLookup) (Gadget × P.K)
      InputBits
      (prodBitEncoding GadgetBits (valueBitEncoding P)) := by
  let source : Program _ RawInstance _ RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding LabelBits
  let label : Program _ Label_booleanCSPFixedLanguageDynamicCopyLookup _ LabelBits :=
    projectSecond RawInstance.complexityBitEncoding LabelBits
  let number : Program _ ℕ _ natBitEncoding :=
    (projectSecond boolBitEncoding natBitEncoding).comp label
  let offset : Program _ ℕ _ natBitEncoding :=
    constant InputBits natBitEncoding P.palette.left.length
  let index : Program _ ℕ _ natBitEncoding :=
    subtract.comp (number.fanout offset)
  let rows : Program _ (List Gadget) _
      (listBitEncoding GadgetBits) :=
    (rawInstanceCopyPaletteCodesProgram P.palette resource.copy
      signatureEncoding).comp source
  let selected : Program _ Gadget _ GadgetBits :=
    (selectFramedListGetD GadgetBits
      (printedCopyPaletteCode P.palette resource.copy 0)).comp
        (index.fanout rows)
  let unit : Program _ P.K _ (valueBitEncoding P) :=
    constant InputBits (valueBitEncoding P) 1
  exact selected.fanout unit

/-- The copy lookup program reads the copy palette code of a variable. -/
@[simp] theorem rawInstanceCopyDynamicLookupProgram_run
    (code : RawInstance) (label : Label_booleanCSPFixedLanguageDynamicCopyLookup) :
    (rawInstanceCopyDynamicLookupProgram P language resource
      signatureEncoding).run (code, label) =
      (((rawInstanceCopyPaletteCodesProgram P.palette resource.copy
        signatureEncoding).run code)[
          label.2 - P.palette.left.length]?.getD
            (printedCopyPaletteCode P.palette resource.copy 0), 1) := by
  rfl

/-- For every checked instance, the single source-wide machine selects
the exact printed realization of the source variable's temporary copy
label. The row-major variable index is derived from the numeric source;
the supplied numbering contributes only cyclic local orders. -/
theorem rawInstanceCopyDynamicLookupProgram_incidence
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (v : Fin code.variableCount) :
    (rawInstanceCopyDynamicLookupProgram P language resource
      signatureEncoding).run
        (code, (false,
          (booleanTemporaryCopyLabel
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)
            P.palette v).val)) =
      (printedCopyPaletteCode P.palette resource.copy
        (booleanCopyDegree
          (code.denoteWeighted language hwell) v), 1) := by
  rw [rawInstanceCopyDynamicLookupProgram_run,
    rawInstanceCopyPaletteCodesProgram_run_semantic
      P.palette resource.copy signatureEncoding language code hwell]
  have hindex :
      (booleanTemporaryCopyLabel
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)
        P.palette v).val - P.palette.left.length = v.val := by
    simp [booleanTemporaryCopyLabel, rawInstanceRowMajorNumbering,
      finCongr]
    rfl
  rw [hindex]
  simp [v.isLt]

/-- The fixed source-wide program agrees, for any checked source, with
the semantic substitution lookup for every valid foreign temporary
label. The semantic family is instance-indexed, while this program is
one machine whose input includes the numeric instance. -/
theorem rawInstanceCopyDynamicLookupProgram_family_agrees
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (arity : ℕ) (label : Label_booleanCSPFixedLanguageDynamicCopyLookup)
    (hvalid : PaletteLabelValid
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) [])
      arity label)
    (hforeign : IsForeignLabel P.palette label) :
    some ((rawInstanceCopyDynamicLookupProgram P language resource
      signatureEncoding).run (code, label)) =
      (((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)).lookupProgram
          P (booleanDirectCopySignatures
            (code.denoteWeighted language hwell)
            (rawInstanceRowMajorNumbering language code hwell numbering)) []).run
              label := by
  let problem := code.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  obtain ⟨v, hlabel, harity⟩ :=
    booleanTemporaryForeignLabel_variable
      problem canonical P.palette arity label hvalid hforeign
  subst label
  subst arity
  rw [rawInstanceCopyDynamicLookupProgram_incidence
    P language resource signatureEncoding code hwell numbering v]
  exact ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted_lookup
    P problem canonical v hvalid hforeign).symm

end SymPlGH.Bridge
