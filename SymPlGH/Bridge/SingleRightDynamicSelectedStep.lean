module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionCircleFree
public import SymPlGH.Bridge.Gadget.GadgetForeignScan
public import SymPlGH.Diagram.CodeLabelledInsertionAssemblerMachine
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Dynamic insertion at a fixed arbitrary right-boundary width

The semantic right signature and the actual replacement gadget are
parameters. The program reads complete host and gadget words, selects the
first foreign right vertex, and performs one checked planar insertion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

variable {width : ℕ}

abbrev SingleRightDynamicSelectedStep.C := LabelledCode (fun _ => Bool × ℕ)
open SingleRightDynamicSelectedStep
noncomputable abbrev SingleRightDynamicSelectedStep.E := closedLabelledRawBackedBitEncoding

/-- A foreign label in a singleton right extension is precisely its new
right binary label. This also checks the selected vertex's physical arity. -/
theorem single_right_singleton_foreign_label
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (P.palette.extend [] [short]) arity label)
    (hforeign : IsForeignLabel P.palette label) :
    arity = width ∧ label = (true, P.palette.right.length) := by
  rcases label with ⟨side, number⟩
  obtain ⟨index, hindex, harity⟩ := hvalid
  cases side with
  | false =>
      have hlt : index.val < P.palette.left.length := by
        simpa [paletteSide, Palette.extend] using index.isLt
      have hge : P.palette.left.length ≤ number := by
        simpa [IsForeignLabel, paletteSide] using hforeign
      omega
  | true =>
      have hlt : index.val < P.palette.right.length + 1 := by
        simpa [paletteSide, Palette.extend] using index.isLt
      have hge : P.palette.right.length ≤ number := by
        simpa [IsForeignLabel, paletteSide] using hforeign
      have hnumber : number = P.palette.right.length := by omega
      have hindexVal : index.val = P.palette.right.length := by omega
      have hindexEq : index = ⟨P.palette.right.length, by
          simp [paletteSide, Palette.extend]⟩ := Fin.ext hindexVal
      subst index
      have hright : short.arity = arity := by
        simpa [paletteSide, Palette.extend] using harity
      exact ⟨(hwidth.symm.trans hright).symm, by simp [hnumber]⟩

/-- The structural checks for one selected insertion. The pair itself
is the input word; proofs of planarity and tensor value are erased. -/
abbrev SingleRightPositiveInsertionInput {d : ℕ} (P : Presentation d)
    (width : ℕ) :=
  { pair : C × C //
    pair.1.shape.WellFormed ∧
    0 < foreignVertexCount P.palette pair.1 ∧
    (∀ vertex : Fin pair.1.shape.vertexCount,
      IsForeignLabel P.palette (pair.1.signatureCode vertex) →
        pair.1.shape.arity vertex = width) ∧
    pair.2.shape.WellFormed ∧
    pair.2.shape.boundaryCount = width }

/-- The bit encoding of `SingleRightPositiveInsertionInput P width`. -/
noncomputable def singleRightPositiveInsertionInputBitEncoding
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    BitEncoding (SingleRightPositiveInsertionInput P width) :=
  BitEncoding.restrict (prodBitEncoding E E)
    (fun pair =>
      pair.1.shape.WellFormed ∧
      0 < foreignVertexCount P.palette pair.1 ∧
      (∀ vertex : Fin pair.1.shape.vertexCount,
        IsForeignLabel P.palette (pair.1.signatureCode vertex) →
          pair.1.shape.arity vertex = width) ∧
      pair.2.shape.WellFormed ∧
      pair.2.shape.boundaryCount = width)

/-- Select the first foreign physical vertex and package the supplied
two-port gadget for the checked insertion assembler. -/
noncomputable def SingleRightPositiveInsertionInput.selectedComponents
    {d : ℕ} {P : Presentation d}
    (input : SingleRightPositiveInsertionInput P width) :
    LabelledCode.SelectedInsertionComponents (fun _ => Bool × ℕ) := by
  let host := input.val.1
  let gadget := input.val.2
  let selected := firstForeignVertex P.palette host input.property.2.1
  have hforeign := firstForeignVertex_foreign
    P.palette host input.property.2.1
  exact ⟨
    (⟨host, input.property.1, selected⟩, gadget),
    input.property.2.2.2.1,
    input.property.2.2.2.2.trans
      (input.property.2.2.1 selected hforeign).symm⟩

noncomputable def singleRightRawSelectedPairProgram
    {d : ℕ} (P : Presentation d) :
    Program (C × C) ((C × ℕ) × C)
      (prodBitEncoding E E)
      (prodBitEncoding (prodBitEncoding E natBitEncoding) E) := by
  let host := projectFirst E E
  let gadget := projectSecond E E
  let selected := host.fanout
    ((firstForeignVertexProgram P.palette).comp host)
  exact selected.fanout gadget

@[simp] theorem singleRightRawSelectedPairProgram_run
    {d : ℕ} (P : Presentation d) (host gadget : C) :
    (singleRightRawSelectedPairProgram P).run (host, gadget) =
      ((host, (firstForeignVertexProgram P.palette).run host), gadget) := rfl

/-- Uniform costed selector for the first foreign right binary row. -/
noncomputable def singleRightSelectedComponentsProgram
    {d : ℕ} (P : Presentation d) :
    Program (SingleRightPositiveInsertionInput P width)
      (LabelledCode.SelectedInsertionComponents (fun _ => Bool × ℕ))
      (singleRightPositiveInsertionInputBitEncoding P width)
      (LabelledCode.selectedInsertionComponentsBitEncoding
        closedVertexLabelEncoding) where
  run := SingleRightPositiveInsertionInput.selectedComponents
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := SingleRightPositiveInsertionInput.selectedComponents)
      (raw := (singleRightRawSelectedPairProgram P).outputSize)
    · intro input; rfl
    · intro input; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := SingleRightPositiveInsertionInput.selectedComponents)
      (raw := (singleRightRawSelectedPairProgram P).polytime)
    · intro input; rfl
    · intro input; rfl

/-- The costed machine inserts the actual gadget at the selected row. -/
noncomputable def singleRightPositiveInsertionProgram
    {d : ℕ} (P : Presentation d) :
    Program (SingleRightPositiveInsertionInput P width) C
      (singleRightPositiveInsertionInputBitEncoding P width) E :=
  (LabelledCode.insertFromSelectedComponentsProgramRawBacked
    closedVertexLabelEncoding).comp
      (singleRightSelectedComponentsProgram P)

/-- The positive insertion program inserts the gadget of a single right vertex. -/
@[simp] theorem singleRightPositiveInsertionProgram_run
    {d : ℕ} (P : Presentation d)
    (input : SingleRightPositiveInsertionInput P width) :
    (singleRightPositiveInsertionProgram P).run input =
      LabelledCode.insertOrientedDependent
        input.selectedComponents.toChecked := rfl

/-- A base-palette gadget removes exactly one foreign occurrence. -/
theorem singleRightPositiveInsertionProgram_count_add_one
    {d : ℕ} (P : Presentation d)
    (input : SingleRightPositiveInsertionInput P width)
    (hsupported : PaletteSupported P.palette input.val.2) :
    foreignVertexCount P.palette
        ((singleRightPositiveInsertionProgram P).run input) + 1 =
      foreignVertexCount P.palette input.val.1 := by
  rw [singleRightPositiveInsertionProgram_run]
  exact foreignVertexCount_insert_add_one P.palette
    input.selectedComponents.toChecked
    (firstForeignVertex_foreign P.palette input.val.1
      input.property.2.1)
    hsupported

/-- A certified host at one sample node supplies the geometric checks
for the uniform encoded insertion machine. The virtual right signature
may depend on the source instance and on the interpolation node. -/
noncomputable def singleRightOneStepInput
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    SingleRightPositiveInsertionInput P width := by
  refine ⟨(host.code, gadget.gadget), host.plane.wellFormed,
    hpositive, ?_, gadget.plane.wellFormed, gadget.interfaceEq⟩
  intro vertex hforeign
  exact (single_right_singleton_foreign_label P short hwidth
    _ _ (host.plane.colorConsistent.1 vertex) hforeign).1

/-- The selected physical label really is the node-dependent virtual
right signature, so the actual gadget has the required boundary shore. -/
theorem singleRightOneStep_selectedLabel
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    host.code.signatureCode
        ((singleRightOneStepInput P short hwidth host gadget
          hpositive).selectedComponents.toChecked.removed) =
      (true, P.palette.right.length) := by
  let selected := firstForeignVertex P.palette host.code hpositive
  have hforeign := firstForeignVertex_foreign
    P.palette host.code hpositive
  exact (single_right_singleton_foreign_label P short hwidth _ _
    (host.plane.colorConsistent.1 selected) hforeign).2

/-- The machine's output, certified as a closed planar code over the
sample-dependent virtual palette. -/
noncomputable def singleRightOneStepOutput
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    ClosedPalettePlaneCode (P.palette.extend [] [short]) := by
  let input := singleRightOneStepInput P short hwidth host gadget hpositive
  let checked := input.selectedComponents.toChecked
  let hGadgetExtended : PalettePlaneCode
      (P.palette.extend [] [short]) gadget.gadget :=
    { wellFormed := gadget.plane.wellFormed
      planar := gadget.plane.planar
      colorConsistent :=
        ⟨PaletteSupported.extend P.palette [] [short]
          gadget.gadget gadget.plane.colorConsistent.1,
          gadget.plane.colorConsistent.2⟩ }
  have hboundary : BoundaryMeetsSide checked.gadget
      (checked.host.signatureCode checked.removed).1 := by
    change BoundaryMeetsSide gadget.gadget
      (host.code.signatureCode checked.removed).1
    rw [singleRightOneStep_selectedLabel P short hwidth
      host gadget hpositive]
    exact gadget.boundary
  have hnew := PalettePlaneCode.insertOrientedDependent_closed
    (P.palette.extend [] [short]) checked host.plane hGadgetExtended
    host.closed hboundary
  refine ⟨(singleRightPositiveInsertionProgram P).run input, ?_, ?_⟩
  · rw [singleRightPositiveInsertionProgram_run]
    exact hnew.1
  · rw [singleRightPositiveInsertionProgram_run]
    exact hnew.2

/-- The selected insertion removes precisely one virtual short row. -/
theorem singleRightOneStepOutput_count_add_one
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    foreignVertexCount P.palette
        (singleRightOneStepOutput P short hwidth host gadget
          hpositive).code + 1 =
      foreignVertexCount P.palette host.code := by
  exact singleRightPositiveInsertionProgram_count_add_one P
    (singleRightOneStepInput P short hwidth host gadget hpositive)
    gadget.plane.colorConsistent.1

/-- Gluing the actual right-boundary gadget creates no new circle at
the interface; its own free circles are retained exactly. -/
theorem singleRightOneStepOutput_circles
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (singleRightOneStepOutput P short hwidth host gadget
      hpositive).code.shape.circles =
      host.code.shape.circles + gadget.gadget.shape.circles := by
  let input := singleRightOneStepInput P short hwidth host gadget hpositive
  let checked := input.selectedComponents.toChecked
  have hGadgetExtended : PaletteColorConsistent
      (P.palette.extend [] [short]) gadget.gadget :=
    ⟨PaletteSupported.extend P.palette [] [short]
        gadget.gadget gadget.plane.colorConsistent.1,
      gadget.plane.colorConsistent.2⟩
  have hboundary : BoundaryMeetsSide checked.gadget
      (checked.host.signatureCode checked.removed).1 := by
    change BoundaryMeetsSide gadget.gadget
      (host.code.signatureCode checked.removed).1
    rw [singleRightOneStep_selectedLabel P short hwidth
      host gadget hpositive]
    exact gadget.boundary
  change (LabelledCode.insertOrientedDependent checked).shape.circles = _
  exact insertOrientedDependent_circles_closedHost
    (P.palette.extend [] [short]) checked
    host.plane.colorConsistent hGadgetExtended host.closed hboundary

private theorem single_right_right_binary_realizes_at
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (arity : ℕ) (harity : arity = width)
    (label : Bool × ℕ)
    (hlabel : label = (true, P.palette.right.length))
    (hinterface : gadget.gadget.shape.boundaryCount = arity)
    (ports : Fin arity → Fin d) :
    (gadget.gadget.denote gadget.plane.wellFormed
      (closedPaletteSignature (P.palette.extend [] [short]))).evaluate
        ((ports ∘ finCongr hinterface) ∘ Fin.revPerm) =
      gadget.scalar *
        closedPaletteSignature (P.palette.extend [] [short])
          arity label ports := by
  cases harity
  cases hlabel
  have heq : hinterface = gadget.interfaceEq := Subsingleton.elim _ _
  rw [heq]
  rw [PaletteSupported.denote_extend P.palette [] [short]
    gadget.gadget gadget.plane.wellFormed
      gadget.plane.colorConsistent.1]
  exact gadget.realizes ports

/-- Exact one-step contraction at the diagram level. The host may still
contain other virtual short rows after this insertion. -/
theorem singleRightOneStepOutput_diagramValue
    {d : ℕ} (P : Presentation d)
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (singleRightOneStepOutput P short hwidth host gadget
      hpositive).diagramValue =
        gadget.scalar * host.diagramValue := by
  let input := singleRightOneStepInput P short hwidth host gadget hpositive
  let checked := input.selectedComponents.toChecked
  let output := singleRightOneStepOutput P short hwidth host gadget hpositive
  have hlabel : checked.host.signatureCode checked.removed =
      (true, P.palette.right.length) :=
    singleRightOneStep_selectedLabel P short hwidth host gadget hpositive
  have harity : checked.host.shape.arity checked.removed = width := by
    exact (single_right_singleton_foreign_label P short hwidth _ _
      (host.plane.colorConsistent.1 checked.removed)
      (firstForeignVertex_foreign P.palette host.code hpositive)).1
  have hrealizes :
      ∀ ports : Fin (checked.host.shape.arity checked.removed) → Fin d,
        (checked.gadget.denote checked.gadgetWellFormed
          (closedPaletteSignature
            (P.palette.extend [] [short]))).evaluate
              ((ports ∘ finCongr checked.interfaceEq) ∘
                Fin.revPerm) =
          gadget.scalar *
            closedPaletteSignature
              (P.palette.extend [] [short])
              (checked.host.shape.arity checked.removed)
              (checked.host.signatureCode checked.removed) ports := by
    intro ports
    exact single_right_right_binary_realizes_at P short gadget _ harity
      _ hlabel checked.interfaceEq ports
  let outputAssignment : Fin output.code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast output.closed boundary)
  let hostAssignment : Fin host.code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast host.closed boundary)
  have hsem :=
    LabelledCode.evaluate_denote_insertOrientedDependent_eq_mul_of_realizesSignature
      checked (closedPaletteSignature (P.palette.extend [] [short]))
      gadget.scalar hrealizes outputAssignment
  have hsem' :
      ((LabelledCode.insertOrientedDependent checked).denote
        (LabelledCode.insertOrientedDependent_wellFormed checked)
        (closedPaletteSignature (P.palette.extend [] [short]))).evaluate
          outputAssignment =
        gadget.scalar *
          (checked.host.denote checked.hostWellFormed
            (closedPaletteSignature (P.palette.extend [] [short]))).evaluate
              hostAssignment := by
    convert hsem using 1
    congr 1
  convert hsem' using 1 <;> rfl

end SymPlGH.Bridge
