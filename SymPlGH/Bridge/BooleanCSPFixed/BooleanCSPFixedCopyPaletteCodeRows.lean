module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderPaletteCode
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyIncidencePrinter
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyNumericDegreeCorrect
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid palette-labelled copy replacement rows

The complete public incidence code or dimension-witnessed numeric CSP
code physically pays for one fixed-palette labelled copy gadget per
variable. Every emitted word has its own actual planar palette
certificate; the labelled code includes the chosen side and palette
index for each vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K]
    (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))

abbrev BooleanCSPFixedCopyPaletteCodeRows.Labelled :=
  LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPFixedCopyPaletteCodeRows
abbrev LabelledEncoding :=
  LabelledCode.rawBackedBitEncoding closedVertexLabelEncoding

/-- The complete incidence word prints one chosen palette-labelled
replacement code per physical left vertex row. -/
noncomputable def rawCodeCopyPaletteCodesProgram :
    Program RawCode (List Labelled)
      rawCodeBitEncoding (listBitEncoding LabelledEncoding) :=
  (mapFramedList
    (unaryPrintedCopyPaletteCodeProgram palette resource
      signatureEncoding)).comp rawCodeCopyDegreesProgram

/-- The copy palette codes program computes the palette codes of the copy rows. -/
@[simp] theorem rawCodeCopyPaletteCodesProgram_run
    (code : RawCode) :
    (rawCodeCopyPaletteCodesProgram palette resource
      signatureEncoding).run code =
      code.left.map fun row =>
        printedCopyPaletteCode palette resource row.ports.length := by
  simp [rawCodeCopyPaletteCodesProgram,
    List.map_map, Function.comp_def]

/-- For a numbered Boolean CSP incidence host, the labelled row list
is indexed by the exact semantic copy degree. -/
theorem rawCodeCopyPaletteCodesProgram_run_incidence
    (problem : WeightedInstance K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (rawCodeCopyPaletteCodesProgram palette resource
      signatureEncoding).run (numbering.rawCode problem) =
      List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
        printedCopyPaletteCode palette resource
          (booleanCopyDegree problem
            (numbering.variableIndex.symm row)) := by
  rw [rawCodeCopyPaletteCodesProgram_run]
  simp only [BooleanCSPIncidenceCodeOrder.rawCode, List.map_ofFn]
  congr 1
  funext row
  simp only [Function.comp_apply, List.length_ofFn]
  rfl

/-- The dimension-witnessed numeric CSP source prints the same
palette-labelled replacements directly from its stored scope entries. -/
noncomputable def rawInstanceCopyPaletteCodesProgram :
    Program RawInstance (List Labelled)
      RawInstance.complexityBitEncoding
      (listBitEncoding LabelledEncoding) :=
  (mapFramedList
    (unaryPrintedCopyPaletteCodeProgram palette resource
      signatureEncoding)).comp rawInstanceCopyDegreesProgram

/-- The palette codes program lists the copy palette code of each variable. -/
@[simp] theorem rawInstanceCopyPaletteCodesProgram_run
    (code : RawInstance) :
    (rawInstanceCopyPaletteCodesProgram palette resource
      signatureEncoding).run code =
      (List.range code.variableCount).map fun index =>
        printedCopyPaletteCode palette resource
          ((code.scopeOccurrenceRow.filter
            fun entry => entry = index).length) := by
  simp only [rawInstanceCopyPaletteCodesProgram,
    Program.comp_run, mapFramedList_run,
    rawInstanceCopyDegreesProgram_run,
    List.map_map, Function.comp_def,
    unaryPrintedCopyPaletteCodeProgram_run]

/-- On a validated source, the printed labelled words are indexed by
the exact native Boolean copy degrees. -/
theorem rawInstanceCopyPaletteCodesProgram_run_semantic
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (rawInstanceCopyPaletteCodesProgram palette resource
      signatureEncoding).run code =
      List.ofFn fun v : Fin code.variableCount =>
        printedCopyPaletteCode palette resource
          (booleanCopyDegree
            (code.denoteWeighted language hwell) v) := by
  change (rawInstanceCopyDegreesProgram.run code).map
      (unaryPrintedCopyPaletteCodeProgram palette resource
        signatureEncoding).run = _
  rw [rawInstanceCopyDegreesProgram_run_semantic
    language code hwell]
  simp only [List.map_ofFn]
  refine congrArg
    (fun f : Fin code.variableCount → Labelled => List.ofFn f) ?_
  funext v
  exact unaryPrintedCopyPaletteCodeProgram_run
    palette resource signatureEncoding _

end SymPlGH.Bridge
