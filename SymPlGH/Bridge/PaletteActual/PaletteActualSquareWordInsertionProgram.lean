module

public import SymPlGH.Bridge.PaletteActual.PaletteActualSquareWordProgram
public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentMachine
public import SymPlGH.Diagram.CodeLabelledOrderedGadgetDependentBridge
public import SymPlGH.Diagram.CodeLabelledSelectedHostMachine
public import SymPlGH.Diagram.CodeLabelledInsertionAssemblerMachine
public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentContraction
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed selected insertion of an actual square-gadget word

The source supplies a well-formed host with one selected vertex of
arity twice the fixed square width, plus a positive generator word.
The word compiler prints a legal physical gadget and the
oriented-insertion TM2 inserts its complete code at that vertex.
This theorem concerns selected planar gadget geometry. Turning the
result into a closed official palette query and proving its context
polynomial equation are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F A : Type} [Field F] [Fintype A]
variable {d width : ℕ} {palette : Palette F d}

/-- Forgetting the gadget's boundary and well-formedness proofs
preserves every byte of its complete raw-backed code. -/
noncomputable def actualSquareWordToLabelledProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (OrderedGadget F d (width + width))
      (LabelledCode (Signature F d))
      (rawBackedBitEncoding (n := width + width) signatureEncoding)
      (LabelledCode.rawBackedBitEncoding signatureEncoding) := by
  let G := rawBackedBitEncoding (n := width + width) signatureEncoding
  let raw := Program.identity G
  exact {
    run := OrderedGadget.toLabelledCode
    outputSize :=
      PolynomialOutputSize.transport_encoding
        (inputMap := id) (rawFunction := id)
        (function := OrderedGadget.toLabelledCode)
        (fun _ => rfl) (fun _ => rfl) raw.outputSize
    polytime :=
      PolytimeComputable.transport_encoding
        (inputMap := id) (rawFunction := id)
        (function := OrderedGadget.toLabelledCode)
        (fun _ => rfl) (fun _ => rfl) raw.polytime }

/-- A selected well-formed host vertex with exactly the boundary
width of an actual square word gadget. -/
def SelectedSquareWordInput
    (_R : ActualSquareWordResources palette width A) :=
  {source :
      LabelledCode.SelectedVertexDependent (Signature F d) ×
        List A //
    source.1.code.shape.arity source.1.vertex = width + width}

/-- The bit encoding of `SelectedSquareWordInput R`. -/
noncomputable def selectedSquareWordInputBitEncoding
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (SelectedSquareWordInput R) :=
  BitEncoding.restrict
    (prodBitEncoding
      (LabelledCode.selectedVertexDependentBitEncoding
        signatureEncoding)
      (listBitEncoding letterEncoding))
    (fun source =>
      source.1.code.shape.arity source.1.vertex = width + width)

/-- The selected insertion request carries the exact printed
positive-word gadget with its width and well-formedness certificates. -/
noncomputable def selectedSquareWordRequest
    (R : ActualSquareWordResources palette width A)
    (source : SelectedSquareWordInput R) :
    LabelledCode.SelectedInsertionComponents (Signature F d) := by
  let gadget := (R.word source.val.2).val
  refine ⟨(source.val.1, gadget.toLabelledCode), ?_⟩
  constructor
  · exact gadget.wellFormed
  · exact gadget.boundaryCount_eq.trans source.property.symm

/-- A polynomial-time standard TM2 pairs the selected host with the
complete physical gadget code printed from its source word. -/
noncomputable def selectedSquareWordRequestProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (SelectedSquareWordInput R)
      (LabelledCode.SelectedInsertionComponents (Signature F d))
      (selectedSquareWordInputBitEncoding R letterEncoding
        signatureEncoding)
      (LabelledCode.selectedInsertionComponentsBitEncoding
        signatureEncoding) := by
  let H := LabelledCode.selectedVertexDependentBitEncoding
    signatureEncoding
  let W := listBitEncoding letterEncoding
  let wordCode :=
    (actualSquareWordToLabelledProgram
      (width := width) signatureEncoding).comp
      (actualSquareWordProgram R letterEncoding
        signatureEncoding)
  let raw := (Program.identity H).parallel wordCode
  let restricted := raw.restrictInput
    (predicate := fun source :
      LabelledCode.SelectedVertexDependent (Signature F d) ×
        List A =>
      source.1.code.shape.arity source.1.vertex = width + width)
  exact restricted.certifyOutput (by
    intro source
    rcases source with ⟨⟨host, letters⟩, hwidth⟩
    simp only [restricted, Program.restrictInput_run, raw,
      Program.parallel_run, Program.identity_run, wordCode,
      Program.comp_run, actualSquareWordProgram_run]
    change ((R.word letters).val.shape.WellFormed ∧
      (R.word letters).val.shape.boundaryCount =
        host.code.shape.arity host.vertex)
    constructor
    · exact (R.word letters).val.wellFormed
    · exact (R.word letters).val.boundaryCount_eq.trans
        hwidth.symm)

/-- The request program computes the selected square word request. -/
@[simp] theorem selectedSquareWordRequestProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : SelectedSquareWordInput R) :
    (selectedSquareWordRequestProgram R letterEncoding
      signatureEncoding).run source =
        selectedSquareWordRequest R source := by
  apply Subtype.ext
  change (source.val.1,
      ((actualSquareWordProgram R letterEncoding
        signatureEncoding).run source.val.2).toLabelledCode) =
    (source.val.1, (R.word source.val.2).val.toLabelledCode)
  rw [actualSquareWordProgram_run]

/-- A costed variable-word selected insertion through the
dependent-label oriented-insertion machine. -/
noncomputable def selectedSquareWordInsertionProgram
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (SelectedSquareWordInput R)
      (LabelledCode (Signature F d))
      (selectedSquareWordInputBitEncoding R letterEncoding
        signatureEncoding)
      (LabelledCode.rawBackedBitEncoding signatureEncoding) :=
  (LabelledCode.insertFromSelectedComponentsProgramRawBacked
    signatureEncoding).comp
      (selectedSquareWordRequestProgram R letterEncoding
        signatureEncoding)

/-- The insertion program inserts the selected square word. -/
@[simp] theorem selectedSquareWordInsertionProgram_run
    (R : ActualSquareWordResources palette width A)
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : SelectedSquareWordInput R) :
    (selectedSquareWordInsertionProgram R letterEncoding
      signatureEncoding).run source =
        LabelledCode.insertOrientedDependent
          (selectedSquareWordRequest R source).toChecked := by
  rw [selectedSquareWordInsertionProgram, Program.comp_run,
    LabelledCode.insertFromSelectedComponentsProgramRawBacked_run,
    selectedSquareWordRequestProgram_run]

end SymPlGH.Bridge
