module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrintedFamily
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid lookup of a temporary Boolean copy replacement

The input contains the complete ordered incidence RawCode and the
selected temporary side-and-index label. The machine prints the
fixed-palette copy gadget row list from that physical source, subtracts
the fixed base-palette left offset, and selects the requested row.
Every output word carries its actual finite palette labels and a unit
scalar. Invalid labels receive a fixed default; the exact theorem is
for the input-specific temporary copy labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Label_booleanCSPFixedCopyDynamicLookup := Bool × ℕ
abbrev BooleanCSPFixedCopyDynamicLookup.LabelEncoding :=
  prodBitEncoding boolBitEncoding natBitEncoding
open BooleanCSPFixedCopyDynamicLookup
abbrev Input_booleanCSPFixedCopyDynamicLookup :=
  prodBitEncoding rawCodeBitEncoding LabelEncoding
abbrev BooleanCSPFixedCopyDynamicLookup.Gadget := LabelledCode (fun _ => Bool × ℕ)
abbrev GadgetEncoding :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

variable (P : Presentation 2)
    (resource : BooleanFiniteCopyResource P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- A complete source word and an arbitrary selected label determine a
total encoded replacement code and unit scalar. On foreign temporary
labels the default branch is never used. -/
noncomputable def rawCodeCopyDynamicLookupProgram :
    Program (RawCode × Label_booleanCSPFixedCopyDynamicLookup) (Gadget × P.K)
      Input_booleanCSPFixedCopyDynamicLookup (prodBitEncoding GadgetEncoding (valueBitEncoding P)) := by
  let raw : Program _ RawCode Input_booleanCSPFixedCopyDynamicLookup rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding LabelEncoding
  let label : Program _ Label_booleanCSPFixedCopyDynamicLookup Input_booleanCSPFixedCopyDynamicLookup LabelEncoding :=
    projectSecond rawCodeBitEncoding LabelEncoding
  let number : Program _ ℕ Input_booleanCSPFixedCopyDynamicLookup natBitEncoding :=
    (projectSecond boolBitEncoding natBitEncoding).comp label
  let offset : Program _ ℕ Input_booleanCSPFixedCopyDynamicLookup natBitEncoding :=
    constant Input_booleanCSPFixedCopyDynamicLookup natBitEncoding P.palette.left.length
  let index : Program _ ℕ Input_booleanCSPFixedCopyDynamicLookup natBitEncoding :=
    subtract.comp (number.fanout offset)
  let rows : Program _ (List Gadget) Input_booleanCSPFixedCopyDynamicLookup
      (listBitEncoding GadgetEncoding) :=
    (rawCodeCopyPaletteCodesProgram P.palette resource
      signatureEncoding).comp raw
  let selected : Program _ Gadget Input_booleanCSPFixedCopyDynamicLookup GadgetEncoding :=
    (selectFramedListGetD GadgetEncoding
      (printedCopyPaletteCode P.palette resource 0)).comp
        (index.fanout rows)
  let unit : Program _ P.K Input_booleanCSPFixedCopyDynamicLookup (valueBitEncoding P) :=
    constant Input_booleanCSPFixedCopyDynamicLookup (valueBitEncoding P) 1
  exact selected.fanout unit

/-- The copy lookup program reads the copy palette code of a label. -/
@[simp] theorem rawCodeCopyDynamicLookupProgram_run
    (code : RawCode) (label : Label_booleanCSPFixedCopyDynamicLookup) :
    (rawCodeCopyDynamicLookupProgram P resource
      signatureEncoding).run (code, label) =
      (((rawCodeCopyPaletteCodesProgram P.palette resource
        signatureEncoding).run code)[
          label.2 - P.palette.left.length]?.getD
            (printedCopyPaletteCode P.palette resource 0), 1) := by
  rfl

/-- On a numbered CSP source, the dynamic machine returns the printed
fixed-palette replacement for the chosen variable. The input includes
the entire public incidence code, so the cost of finding and printing
the possibly unbounded copy spider is charged to the source. -/
theorem rawCodeCopyDynamicLookupProgram_incidence
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable) :
    (rawCodeCopyDynamicLookupProgram P resource
      signatureEncoding).run
        (numbering.rawCode problem,
          (false, (booleanTemporaryCopyLabel problem numbering
            P.palette v).val)) =
      (printedCopyPaletteCode P.palette resource
        (booleanCopyDegree problem v), 1) := by
  rw [rawCodeCopyDynamicLookupProgram_run,
    rawCodeCopyPaletteCodesProgram_run_incidence]
  simp [booleanTemporaryCopyLabel]

/-- The dynamic source-paid lookup agrees at every valid foreign
label with the input-specific semantic substitution table. The
semantic table alone does not provide a uniform cost bound. -/
theorem rawCodeCopyDynamicLookupProgram_family_agrees
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)
    (arity : ℕ) (label : Label_booleanCSPFixedCopyDynamicLookup)
    (hvalid : PaletteLabelValid
      (P.palette.extend
        (booleanDirectCopySignatures problem numbering) [])
      arity label)
    (hforeign : IsForeignLabel P.palette label) :
    some ((rawCodeCopyDynamicLookupProgram P right.copy
      signatureEncoding).run (numbering.rawCode problem, label)) =
      ((right.copyFamilyPrinted P problem numbering).lookupProgram P
        (booleanDirectCopySignatures problem numbering) []).run
          label := by
  obtain ⟨v, hlabel, harity⟩ :=
    booleanTemporaryForeignLabel_variable
      problem numbering P.palette arity label hvalid hforeign
  subst label
  subst arity
  rw [rawCodeCopyDynamicLookupProgram_incidence,
    right.copyFamilyPrinted_lookup P problem numbering v
      hvalid hforeign]

end SymPlGH.Bridge
