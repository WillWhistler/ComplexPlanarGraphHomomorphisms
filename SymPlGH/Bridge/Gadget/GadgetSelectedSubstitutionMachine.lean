module

public import SymPlGH.Bridge.Gadget.GadgetSelectedLabelMachine
public import SymPlGH.Diagram.OrderedGadgetIdentity

/-!
# Costed substitution from a selected foreign host

The input word is one raw-backed labelled host and a binary selected
vertex index. Its erased certificate says the host is closed, planar and
palette-valid, and that the selected label is foreign. The machine looks
up the fixed gadget and scalar, routes the gadget beside the selected host,
assembles the checked insertion word, and runs the insertion machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- A selected foreign vertex of a certified closed extended-palette
host. The proof fields are erased from the selected-host word. -/
abbrev ForeignSelectedHost :=
  { request : LabelledCode.SelectedVertexDependent
      (fun _ => Bool × ℕ) //
    PalettePlaneCode (P.palette.extend newLeft newRight)
      request.code ∧
    request.code.shape.boundaryCount = 0 ∧
    IsForeignLabel P.palette
      (request.code.signatureCode request.vertex) }

/-- The bit encoding of `ForeignSelectedHost P newLeft newRight`. -/
noncomputable def foreignSelectedHostBitEncoding :
    BitEncoding (ForeignSelectedHost P newLeft newRight) :=
  BitEncoding.restrict
    (LabelledCode.selectedVertexDependentBitEncoding
      closedVertexLabelEncoding)
    (fun request =>
      PalettePlaneCode (P.palette.extend newLeft newRight)
        request.code ∧
      request.code.shape.boundaryCount = 0 ∧
      IsForeignLabel P.palette
        (request.code.signatureCode request.vertex))

/-- The closed plane code of a selected foreign host. -/
def ForeignSelectedHost.toClosed
    (input : ForeignSelectedHost P newLeft newRight) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) :=
  ⟨input.val.code, input.property.1, input.property.2.1⟩

/-- The selected vertex of a foreign selected host has a foreign label. -/
theorem ForeignSelectedHost.foreign
    (input : ForeignSelectedHost P newLeft newRight) :
    IsForeignLabel P.palette
      ((input.toClosed P newLeft newRight).code.signatureCode
        input.val.vertex) :=
  input.property.2.2

/-- The certified component pair and scalar selected by the family. -/
noncomputable def ForeignSelectedHost.replacementData
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : ForeignSelectedHost P newLeft newRight) :
    LabelledCode.SelectedInsertionComponents
      (fun _ => Bool × ℕ) × P.K :=
  ((input.toClosed P newLeft newRight).replacementComponents
      P newLeft newRight family input.val.vertex
      (input.foreign P newLeft newRight),
    ((input.toClosed P newLeft newRight).replacement
      P newLeft newRight family input.val.vertex
      (input.foreign P newLeft newRight)).scalar)

/-- A fixed default is used only on invalid table queries. The input
type here guarantees the selected query is valid and foreign. -/
def defaultReplacement :
    LabelledCode (fun _ => Bool × ℕ) × P.K :=
  (⟨ShapeCode.empty, fun vertex => Fin.elim0 vertex⟩, 1)

noncomputable def selectedReplacementPairProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program
      (LabelledCode.SelectedVertexDependent
        (fun _ => Bool × ℕ))
      (LabelledCode (fun _ => Bool × ℕ) × P.K)
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding)
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        (valueBitEncoding P)) :=
  (optionGetD
    (prodBitEncoding closedLabelledRawBackedBitEncoding
      (valueBitEncoding P))
    (defaultReplacement P)).comp
      (family.selectedReplacementDataProgram
        P newLeft newRight)

noncomputable def rawReplacementDataProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program
      (LabelledCode.SelectedVertexDependent
        (fun _ => Bool × ℕ))
      ((LabelledCode.SelectedVertexDependent
          (fun _ => Bool × ℕ) ×
          LabelledCode (fun _ => Bool × ℕ)) × P.K)
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding)
      (prodBitEncoding
        (prodBitEncoding
          (LabelledCode.selectedVertexDependentBitEncoding
            closedVertexLabelEncoding)
          closedLabelledRawBackedBitEncoding)
        (valueBitEncoding P)) :=
  (associateLeftProduct
    (LabelledCode.selectedVertexDependentBitEncoding
      closedVertexLabelEncoding)
    closedLabelledRawBackedBitEncoding (valueBitEncoding P)).comp
    ((Program.identity
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding)).fanout
      (selectedReplacementPairProgram P newLeft newRight family))

theorem rawReplacementDataProgram_foreign
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : ForeignSelectedHost P newLeft newRight) :
    (rawReplacementDataProgram P newLeft newRight family).run
        input.val =
      ((input.val,
        ((input.toClosed P newLeft newRight).replacement
          P newLeft newRight family input.val.vertex
          (input.foreign P newLeft newRight)).gadget),
        ((input.toClosed P newLeft newRight).replacement
          P newLeft newRight family input.val.vertex
          (input.foreign P newLeft newRight)).scalar) := by
  have hlookup :=
    (input.toClosed P newLeft newRight).selectedReplacementDataProgram_host
      P newLeft newRight family input.val.vertex
      (input.foreign P newLeft newRight)
  change (family.selectedReplacementDataProgram
      P newLeft newRight).run input.val = _ at hlookup
  change (associateLeftProduct
    (LabelledCode.selectedVertexDependentBitEncoding
      closedVertexLabelEncoding)
    closedLabelledRawBackedBitEncoding
    (valueBitEncoding P)).run
    (input.val,
      ((family.selectedReplacementDataProgram
        P newLeft newRight).run input.val).getD
          (defaultReplacement P)) = _
  rw [hlookup]
  rfl

/-- A standard polynomial-time TM2 constructs the checked component pair
and exact scalar from the selected foreign host word. -/
noncomputable def foreignReplacementDataProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (ForeignSelectedHost P newLeft newRight)
      (LabelledCode.SelectedInsertionComponents
        (fun _ => Bool × ℕ) × P.K)
      (foreignSelectedHostBitEncoding P newLeft newRight)
      (prodBitEncoding
        (LabelledCode.selectedInsertionComponentsBitEncoding
          closedVertexLabelEncoding)
        (valueBitEncoding P)) where
  run := ForeignSelectedHost.replacementData P newLeft newRight family
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function :=
        ForeignSelectedHost.replacementData
          P newLeft newRight family)
      (raw :=
        (rawReplacementDataProgram
          P newLeft newRight family).outputSize)
    · intro input
      rfl
    · intro input
      rw [rawReplacementDataProgram_foreign]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function :=
        ForeignSelectedHost.replacementData
          P newLeft newRight family)
      (raw :=
        (rawReplacementDataProgram
          P newLeft newRight family).polytime)
    · intro input
      rfl
    · intro input
      rw [rawReplacementDataProgram_foreign]
      rfl

/-- The encoded selected-host input is processed through checked
insertion while retaining its exact projective scalar. -/
noncomputable def foreignReplacementStepProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (ForeignSelectedHost P newLeft newRight)
      (LabelledCode (fun _ => Bool × ℕ) × P.K)
      (foreignSelectedHostBitEncoding P newLeft newRight)
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        (valueBitEncoding P)) :=
  ((LabelledCode.insertFromSelectedComponentsProgramRawBacked
    closedVertexLabelEncoding).mapFirst (valueBitEncoding P)).comp
    (foreignReplacementDataProgram P newLeft newRight family)

/-- The step program returns the exact semantic replacement code and
the scalar by which its diagram value differs from the host. -/
theorem foreignReplacementStepProgram_run
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : ForeignSelectedHost P newLeft newRight) :
    (foreignReplacementStepProgram
      P newLeft newRight family).run input =
      (((input.toClosed P newLeft newRight).replaceForeign
          P newLeft newRight family input.val.vertex
          (input.foreign P newLeft newRight)).code,
        ((input.toClosed P newLeft newRight).replacement
          P newLeft newRight family input.val.vertex
          (input.foreign P newLeft newRight)).scalar) := by
  apply Prod.ext
  · symm
    exact (input.toClosed P newLeft newRight).replaceForeign_code_eq_insertFromComponents
      P newLeft newRight family input.val.vertex
      (input.foreign P newLeft newRight)
  · rfl

end SymPlGH.Bridge
