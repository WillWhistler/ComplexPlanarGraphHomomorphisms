module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStageConstraint
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualCopyBoundTransport
public import SymPlGH.Bridge.SingleRightDynamicSelectedStep
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# A fixed actual ternary gadget as a raw-backed insertion machine

The physical gadget is fixed before the source instance is read. The
selected host can use an input-dependent bounded-copy palette: its
palette certificate is erased, and the machine sees only the selected
labelled code and a proof-erased ternary arity check.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuFixedActualRawInsertion.Selected :=
  LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ)
open BooleanCSPCaiFuFixedActualRawInsertion
noncomputable abbrev BooleanCSPCaiFuFixedActualRawInsertion.SelectedBits :=
  LabelledCode.selectedVertexDependentBitEncoding
    closedVertexLabelEncoding
abbrev BooleanCSPCaiFuFixedActualRawInsertion.Code := LabelledCode (fun _ => Bool × ℕ)
abbrev BooleanCSPCaiFuFixedActualRawInsertion.CodeBits := closedLabelledRawBackedBitEncoding

/-- The only input condition needed to insert a fixed ternary gadget.
It does not mention the palette or its source-dependent copy bound. -/
def CaiFuFixedActualSelectedInput :=
  { request : Selected //
    request.code.shape.arity request.vertex = 3 }

/-- The bit encoding of `CaiFuFixedActualSelectedInput`. -/
noncomputable def caiFuFixedActualSelectedInputBitEncoding :
    BitEncoding CaiFuFixedActualSelectedInput :=
  BitEncoding.restrict SelectedBits
    (fun request => request.code.shape.arity request.vertex = 3)

/-- Pair the complete selected host with the fixed physical gadget. -/
noncomputable def PaletteFormalBoundary.fixedActualSelectedComponents
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (input : CaiFuFixedActualSelectedInput) :
    LabelledCode.SelectedInsertionComponents (fun _ => Bool × ℕ) := by
  refine ⟨(input.val, actual.cert.labelledCode), ?_⟩
  exact ⟨actual.gadget.wellFormed,
    actual.gadget.boundaryCount_eq.trans input.property.symm⟩

/-- A fixed-gadget TM2 prints the selected insertion packet. -/
noncomputable def PaletteFormalBoundary.fixedActualSelectedComponentsProgram
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false)) :
    Program CaiFuFixedActualSelectedInput
      (LabelledCode.SelectedInsertionComponents
        (fun _ => Bool × ℕ))
      caiFuFixedActualSelectedInputBitEncoding
      (LabelledCode.selectedInsertionComponentsBitEncoding
        closedVertexLabelEncoding) := by
  let raw : Program Selected (Selected × Code) SelectedBits
      (prodBitEncoding SelectedBits CodeBits) :=
    (Program.identity SelectedBits).fanout
      (constant SelectedBits CodeBits actual.cert.labelledCode)
  let restricted := raw.restrictInput
    (predicate := fun request : Selected =>
      request.code.shape.arity request.vertex = 3)
  exact restricted.certifyOutput (by
    intro input
    change actual.cert.labelledCode.shape.WellFormed ∧
      actual.cert.labelledCode.shape.boundaryCount =
        input.val.code.shape.arity input.val.vertex
    exact ⟨actual.gadget.wellFormed,
      actual.gadget.boundaryCount_eq.trans input.property.symm⟩)

/-- The selected components program computes the components for inserting the actual boundary. -/
@[simp] theorem PaletteFormalBoundary.fixedActualSelectedComponentsProgram_run
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (input : CaiFuFixedActualSelectedInput) :
    actual.fixedActualSelectedComponentsProgram.run input =
      actual.fixedActualSelectedComponents input := by
  apply Subtype.ext
  rfl

/-- One raw-backed selected insertion with the fixed actual gadget. -/
noncomputable def PaletteFormalBoundary.fixedActualSelectedInsertionProgram
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false)) :
    Program CaiFuFixedActualSelectedInput Code
      caiFuFixedActualSelectedInputBitEncoding CodeBits :=
  (LabelledCode.insertFromSelectedComponentsProgramRawBacked
    closedVertexLabelEncoding).comp
      actual.fixedActualSelectedComponentsProgram

/-- The selected insertion program inserts the actual boundary along the selected components. -/
@[simp] theorem PaletteFormalBoundary.fixedActualSelectedInsertionProgram_run
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (input : CaiFuFixedActualSelectedInput) :
    actual.fixedActualSelectedInsertionProgram.run input =
      LabelledCode.insertOrientedDependent
        (actual.fixedActualSelectedComponents input).toChecked := by
  rw [PaletteFormalBoundary.fixedActualSelectedInsertionProgram,
    Program.comp_run,
    LabelledCode.insertFromSelectedComponentsProgramRawBacked_run,
    actual.fixedActualSelectedComponentsProgram_run]

/-- A widened copy palette leaves the complete raw gadget word fixed. -/
theorem PaletteFormalBoundary.widenCaiFuCopyBound_labelledCode
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    {small large : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right small)
      (fun _ : Fin 3 => false))
    (hle : small ≤ large) :
    (actual.widenCaiFuCopyBound hle).cert.labelledCode =
      actual.cert.labelledCode := by
  change (⟨actual.gadget.shape, actual.caiFuCopyLabel⟩ : Code) =
    ⟨actual.gadget.shape, actual.cert.labels⟩
  congr 1
  funext vertex
  exact actual.widenCaiFuCopyBound_label hle vertex

/-- Erase a certified foreign selected host to the uniform ternary
input. The selected vertex remains the very same physical vertex. -/
noncomputable def caiFuFixedActualForeignInput
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel Q.palette
      (host.code.signatureCode removed)) :
    CaiFuFixedActualSelectedInput := by
  have hvalid := host.plane.colorConsistent.1 removed
  have harity := (single_right_singleton_foreign_label
    (width := 3) Q (caiFuActualTernarySignature table)
      rfl _ _ hvalid hforeign).1
  exact ⟨⟨host.code, host.plane.wellFormed, removed⟩, harity⟩

/-- Any semantic replacement using this fixed raw gadget is exactly
the output of the uniform, raw-backed insertion TM2. -/
theorem PaletteFormalBoundary.fixedActualSelectedInsertionProgram_eq_replaceForeign
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (family : FixedPaletteSubstitution Q []
      [caiFuActualTernarySignature table])
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel Q.palette
      (host.code.signatureCode removed))
    (hgadget :
      (host.replacement Q [] [caiFuActualTernarySignature table]
        family removed hforeign).gadget =
          actual.cert.labelledCode) :
    actual.fixedActualSelectedInsertionProgram.run
      (caiFuFixedActualForeignInput Q table host removed hforeign) =
    (host.replaceForeign Q [] [caiFuActualTernarySignature table]
      family removed hforeign).code := by
  rw [actual.fixedActualSelectedInsertionProgram_run]
  change LabelledCode.insertOrientedDependent
      (actual.fixedActualSelectedComponents
        (caiFuFixedActualForeignInput Q table host removed hforeign)).toChecked =
    LabelledCode.insertOrientedDependent
      (host.replacementInput Q [] [caiFuActualTernarySignature table]
        family removed hforeign)
  congr 1
  unfold PaletteFormalBoundary.fixedActualSelectedComponents
    LabelledCode.SelectedInsertionComponents.toChecked
    ClosedPalettePlaneCode.replacementInput
  simp only [hgadget]
  rfl

/-- The fixed small-bound program inserts exactly the semantic gadget
after the actual boundary is widened to the input's copy bound. The
program itself has no parameter for that bound. -/
theorem PaletteFormalBoundary.fixedActualSelectedInsertionProgram_widenedReplacement
    (P : Presentation 2)
    {small large : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (hle : small ≤ large)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htableWide : ∀ ports : Fin 3 → Fin 2,
      (actual.widenCaiFuCopyBound hle).sourceValue ports =
        scalar * table ports)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel
      (caiFuBoundedCopyPresentation P large).palette
      (host.code.signatureCode removed)) :
    actual.fixedActualSelectedInsertionProgram.run
      (caiFuFixedActualForeignInput
        (caiFuBoundedCopyPresentation P large) table
        host removed hforeign) =
    (host.replaceForeign (caiFuBoundedCopyPresentation P large)
      [] [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        (caiFuBoundedCopyPresentation P large) table
        (actual.widenCaiFuCopyBound hle)
        scalar hscalar htableWide)
      removed hforeign).code := by
  let Q := caiFuBoundedCopyPresentation P large
  apply actual.fixedActualSelectedInsertionProgram_eq_replaceForeign
    Q table
    (caiFuActualTernaryPhysicalFamily Q table
      (actual.widenCaiFuCopyBound hle)
      scalar hscalar htableWide)
    host removed hforeign
  exact (actualReplacement_gadget_eq Q table
    (actual.widenCaiFuCopyBound hle) scalar hscalar
    htableWide host removed hforeign).trans
    (actual.widenCaiFuCopyBound_labelledCode hle)

end SymPlGH.Bridge
