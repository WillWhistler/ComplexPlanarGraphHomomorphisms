module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEQcBoundTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualRawInsertion

/-!
# Bound-erased insertion of one fixed actual binary boundary

The machine sees the complete selected physical host and one fixed
actual binary gadget. Neither the host's source-dependent EQc arity
bound nor its palette-validity proof appears in the encoded word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuOrderedFixedBinaryInsertion.Selected :=
  LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ)
open BooleanCSPCaiFuOrderedFixedBinaryInsertion
noncomputable abbrev BooleanCSPCaiFuOrderedFixedBinaryInsertion.SelectedBits :=
  LabelledCode.selectedVertexDependentBitEncoding
    closedVertexLabelEncoding
abbrev BooleanCSPCaiFuOrderedFixedBinaryInsertion.Code := LabelledCode (fun _ => Bool × ℕ)
abbrev BooleanCSPCaiFuOrderedFixedBinaryInsertion.CodeBits := closedLabelledRawBackedBitEncoding

/-- One selected raw physical vertex with two ordered incident ports.
The source palette and its input-dependent arity bound are erased. -/
def CaiFuFixedBinaryActualSelectedInput :=
  { request : Selected //
    request.code.shape.arity request.vertex = 2 }

/-- The bit encoding of `CaiFuFixedBinaryActualSelectedInput`. -/
noncomputable def caiFuFixedBinaryActualSelectedInputBitEncoding :
    BitEncoding CaiFuFixedBinaryActualSelectedInput :=
  BitEncoding.restrict SelectedBits
    (fun request => request.code.shape.arity request.vertex = 2)

/-- The actual fixed binary gadget and the selected host form exactly
the certified oriented-insertion packet. -/
noncomputable def PaletteFormalBoundary.fixedBinaryActualComponents
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput) :
    LabelledCode.SelectedInsertionComponents (fun _ => Bool × ℕ) := by
  refine ⟨(input.val, actual.cert.labelledCode), ?_⟩
  exact ⟨actual.gadget.wellFormed,
    actual.gadget.boundaryCount_eq.trans input.property.symm⟩

/-- Print the fixed gadget once beside the selected host. The two
ordered interface ports and the entire host are paid by the input word. -/
noncomputable def PaletteFormalBoundary.fixedBinaryActualComponentsProgram
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    Program CaiFuFixedBinaryActualSelectedInput
      (LabelledCode.SelectedInsertionComponents
        (fun _ => Bool × ℕ))
      caiFuFixedBinaryActualSelectedInputBitEncoding
      (LabelledCode.selectedInsertionComponentsBitEncoding
        closedVertexLabelEncoding) := by
  let raw : Program Selected (Selected × Code) SelectedBits
      (prodBitEncoding SelectedBits CodeBits) :=
    (Program.identity SelectedBits).fanout
      (constant SelectedBits CodeBits actual.cert.labelledCode)
  let restricted := raw.restrictInput
    (predicate := fun request : Selected =>
      request.code.shape.arity request.vertex = 2)
  exact restricted.certifyOutput (by
    intro input
    change actual.cert.labelledCode.shape.WellFormed ∧
      actual.cert.labelledCode.shape.boundaryCount =
        input.val.code.shape.arity input.val.vertex
    exact ⟨actual.gadget.wellFormed,
      actual.gadget.boundaryCount_eq.trans input.property.symm⟩)

/-- The components program computes the components for inserting the binary boundary. -/
@[simp] theorem PaletteFormalBoundary.fixedBinaryActualComponentsProgram_run
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput) :
    actual.fixedBinaryActualComponentsProgram.run input =
      actual.fixedBinaryActualComponents input := by
  apply Subtype.ext
  rfl

/-- The generic raw-backed insertion TM2 at a fixed binary
gadget, with no arity bound in its input or output type. -/
noncomputable def PaletteFormalBoundary.fixedBinaryActualInsertionProgram
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    Program CaiFuFixedBinaryActualSelectedInput Code
      caiFuFixedBinaryActualSelectedInputBitEncoding CodeBits :=
  (LabelledCode.insertFromSelectedComponentsProgramRawBacked
    closedVertexLabelEncoding).comp
      actual.fixedBinaryActualComponentsProgram

/-- The insertion program inserts the binary boundary along the components. -/
@[simp] theorem PaletteFormalBoundary.fixedBinaryActualInsertionProgram_run
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput) :
    actual.fixedBinaryActualInsertionProgram.run input =
      LabelledCode.insertOrientedDependent
        (actual.fixedBinaryActualComponents input).toChecked := by
  rw [PaletteFormalBoundary.fixedBinaryActualInsertionProgram,
    Program.comp_run,
    LabelledCode.insertFromSelectedComponentsProgramRawBacked_run,
    actual.fixedBinaryActualComponentsProgram_run]

/-- Widening the source-paid EQc bound leaves the exact machine's
fixed gadget word untouched, including all internal parity arities. -/
theorem PaletteFormalBoundary.fixedBinaryActualInsertionProgram_widen
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    {small large : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette right small)
      (fun _ : Fin 2 => false))
    (hle : small ≤ large)
    (input : CaiFuFixedBinaryActualSelectedInput) :
    (actual.widenCaiFuEQcBound hle).fixedBinaryActualInsertionProgram.run
        input =
      actual.fixedBinaryActualInsertionProgram.run input := by
  rw [PaletteFormalBoundary.fixedBinaryActualInsertionProgram_run,
    PaletteFormalBoundary.fixedBinaryActualInsertionProgram_run]
  have hcomponents :
      (actual.widenCaiFuEQcBound hle).fixedBinaryActualComponents input =
        actual.fixedBinaryActualComponents input := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact actual.widenCaiFuEQcBound_labelledCode hle
  rw [hcomponents]

/-- Erase one selected foreign binary host vertex to the fixed two-port
insertion input, retaining the exact physical vertex index and order. -/
noncomputable def caiFuFixedBinaryActualForeignInput
    (Q : Presentation 2)
    (table : (Fin 2 → Fin 2) → Q.K)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuBinaryCoreSignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel Q.palette
      (host.code.signatureCode removed)) :
    CaiFuFixedBinaryActualSelectedInput := by
  have hvalid := host.plane.colorConsistent.1 removed
  have harity := (caiFuBinaryCore_foreign_unique
    Q.palette table _ _ hvalid hforeign).1
  exact ⟨⟨host.code, host.plane.wellFormed, removed⟩, harity⟩

/-- When the certified replacement is the chosen fixed physical
gadget, its generic semantic insertion is exactly the raw-backed TM2
output at the same selected vertex. -/
theorem PaletteFormalBoundary.fixedBinaryActualInsertionProgram_eq_replaceForeign
    {F : Type} [Field F] {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (Q : Presentation 2)
    (table : (Fin 2 → Fin 2) → Q.K)
    (family : FixedPaletteSubstitution Q []
      [caiFuBinaryCoreSignature table])
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuBinaryCoreSignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel Q.palette
      (host.code.signatureCode removed))
    (hgadget :
      (host.replacement Q [] [caiFuBinaryCoreSignature table]
        family removed hforeign).gadget =
          actual.cert.labelledCode) :
    actual.fixedBinaryActualInsertionProgram.run
      (caiFuFixedBinaryActualForeignInput
        Q table host removed hforeign) =
    (host.replaceForeign Q [] [caiFuBinaryCoreSignature table]
      family removed hforeign).code := by
  rw [actual.fixedBinaryActualInsertionProgram_run]
  change LabelledCode.insertOrientedDependent
      (actual.fixedBinaryActualComponents
        (caiFuFixedBinaryActualForeignInput
          Q table host removed hforeign)).toChecked =
    LabelledCode.insertOrientedDependent
      (host.replacementInput Q [] [caiFuBinaryCoreSignature table]
        family removed hforeign)
  congr 1
  unfold PaletteFormalBoundary.fixedBinaryActualComponents
    LabelledCode.SelectedInsertionComponents.toChecked
    ClosedPalettePlaneCode.replacementInput
  simp only [hgadget]
  rfl

private theorem caiFuBinaryCoreFamily_gadget_eq
    (Q : Presentation 2)
    (table : (Fin 2 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (Q.palette.extend [] [caiFuBinaryCoreSignature table])
      arity label)
    (hforeign : IsForeignLabel Q.palette label) :
    ((caiFuBinaryCoreSubstitutionFamily Q table actual scalar
      hscalar htable).realization arity label hvalid hforeign).gadget =
        actual.cert.labelledCode := by
  unfold caiFuBinaryCoreSubstitutionFamily caiFuRightSignatureSubstitutionFamily
  generalize_proofs hunique htableProof hreverse at ⊢
  dsimp only
  cases hunique arity label hvalid hforeign with
  | intro harity hlabel =>
      cases harity
      cases hlabel
      simp [AdjoinedGadgetRealization.ofScaledActualBoundary]
      rfl

/-- For the actual binary-core family, the semantic selected gadget
is literally the fixed actual labelled word, even with duplicate
occurrences of the adjoined right label. -/
theorem caiFuBinaryCoreReplacement_gadget_eq
    (Q : Presentation 2)
    (table : (Fin 2 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuBinaryCoreSignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel Q.palette
      (host.code.signatureCode removed)) :
    (host.replacement Q [] [caiFuBinaryCoreSignature table]
      (caiFuBinaryCoreSubstitutionFamily Q table actual scalar
        hscalar htable) removed hforeign).gadget =
          actual.cert.labelledCode := by
  exact caiFuBinaryCoreFamily_gadget_eq Q table actual scalar hscalar
    htable (host.code.shape.arity removed)
    (host.code.signatureCode removed)
    (host.plane.colorConsistent.1 removed) hforeign

/-- The fixed binary insertion TM2 computes the semantic replacement
step for the source-paid larger EQc palette. The machine retains its
original small gadget word and has no large-bound parameter. -/
theorem PaletteFormalBoundary.fixedBinaryActualInsertionProgram_widenedReplacement
    (P : Presentation 2)
    {small large : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (hle : small ≤ large)
    (table : (Fin 2 → Fin 2) → P.K)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel
      (caiFuBoundedEQcPresentation P large).palette
      (host.code.signatureCode removed)) :
    actual.fixedBinaryActualInsertionProgram.run
      (caiFuFixedBinaryActualForeignInput
        (caiFuBoundedEQcPresentation P large) table
        host removed hforeign) =
    (host.replaceForeign (caiFuBoundedEQcPresentation P large)
      [] [caiFuBinaryCoreSignature table]
      (caiFuBinaryCoreSubstitutionFamily
        (caiFuBoundedEQcPresentation P large) table
        (actual.widenCaiFuEQcBound hle) scalar hscalar
        (by intro ports
            exact htable ports))
      removed hforeign).code := by
  let Q := caiFuBoundedEQcPresentation P large
  let actualWide := actual.widenCaiFuEQcBound hle
  have htableWide : ∀ ports : Fin 2 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
    intro ports
    exact htable ports
  rw [← actual.fixedBinaryActualInsertionProgram_widen hle]
  apply actualWide.fixedBinaryActualInsertionProgram_eq_replaceForeign
    Q table
    (caiFuBinaryCoreSubstitutionFamily
      Q table actualWide scalar hscalar htableWide)
    host removed hforeign
  exact caiFuBinaryCoreReplacement_gadget_eq Q table
    actualWide scalar hscalar htableWide host removed hforeign

end SymPlGH.Bridge
