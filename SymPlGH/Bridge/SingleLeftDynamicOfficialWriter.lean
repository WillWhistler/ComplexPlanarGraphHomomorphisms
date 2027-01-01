module

public import SymPlGH.Bridge.Palette.PaletteLabelSideSwap
public import SymPlGH.Bridge.SingleRightDynamicOfficialWriter
public import SymPlGH.Bridge.SingleRightDynamicMarkerFold
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionCumulative
public import SymPlGH.Bridge.Palette.PaletteCodeLabelProvenance
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Source-paid replacement of a left label by a supplied gadget

The two shore relabellings reuse the complete dynamic right-label
compiler. It reads the actual host and replacement codes and generates
one iteration marker per foreign vertex from the host itself.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

abbrev SingleLeftDynamicOfficialWriter.Code := LabelledCode (fun _ => Bool × ℕ)
open SingleLeftDynamicOfficialWriter
abbrev SingleLeftDynamicOfficialWriter.CodeBits := closedLabelledRawBackedBitEncoding

variable {d width : ℕ} (P : Presentation d)

/-- The presentation with its palette shores exchanged. -/
abbrev swapPresentationSides : Presentation d := { P with palette := swapPaletteSides P.palette }

/-- Swapping the sides of a presentation twice recovers the palette. -/
@[simp] theorem swapPresentationSides_palette_swap :
    swapPaletteSides (swapPresentationSides P).palette = P.palette := by
  change swapPaletteSides (swapPaletteSides P.palette) = P.palette
  generalize P.palette = palette
  cases palette
  rfl

/-- Swapping sides turns a left extension into a right extension. -/
theorem swapPaletteSides_extend_left (short : Statement.Signature P.K d) :
    swapPaletteSides (P.palette.extend [short] []) =
      (swapPresentationSides P).palette.extend [] [short] := by
  simp [swapPresentationSides, swapPaletteSides, Palette.extend, List.append_nil]

/-- A closed host with one appended left label and one actual left
replacement of matching width. The short table itself is erased. -/
abbrev SingleLeftDynamicInput (width : ℕ) :=
  { pair : Code × Code //
    (∃ short : Statement.Signature P.K d,
      short.arity = width ∧ PalettePlaneCode (P.palette.extend [short] []) pair.1) ∧
    pair.1.shape.boundaryCount = 0 ∧
    PalettePlaneCode P.palette pair.2 ∧ pair.2.shape.boundaryCount = width ∧
    BoundaryMeetsSide pair.2 false }

/-- The bit encoding of `SingleLeftDynamicInput P width`. -/
def singleLeftDynamicInputBitEncoding :
    BitEncoding (SingleLeftDynamicInput P width) :=
  BitEncoding.restrict (prodBitEncoding CodeBits CodeBits) _

/-- A left dynamic input as a right dynamic state of the swapped presentation. -/
def SingleLeftDynamicInput.toRightState (input : SingleLeftDynamicInput P width) :
    SingleRightDynamicState (swapPresentationSides P) width := by
  refine ⟨(swapLabelledSides input.val.1, swapLabelledSides input.val.2), ?_,
    input.property.2.1, input.property.2.2.1.swapLabelledSides, input.property.2.2.2.1,
    input.property.2.2.2.2.swapLabelledSides⟩
  obtain ⟨short, arity, host⟩ := input.property.1
  exact ⟨short, arity, (swapPaletteSides_extend_left P short) ▸ host.swapLabelledSides⟩

def singleLeftToRightStateProgram :
    Program (SingleLeftDynamicInput P width) (SingleRightDynamicState (swapPresentationSides P) width)
      (singleLeftDynamicInputBitEncoding P) (singleRightDynamicStateBitEncoding (swapPresentationSides P) width) where
  run := SingleLeftDynamicInput.toRightState P
  outputSize := PolynomialOutputSize.transport_encoding
    (inputMap := Subtype.val) (rawFunction := (swapLabelledSidesProgram.parallel swapLabelledSidesProgram).run)
    (function := SingleLeftDynamicInput.toRightState P)
    (fun _ => rfl) (fun _ => rfl) (swapLabelledSidesProgram.parallel swapLabelledSidesProgram).outputSize
  polytime := PolytimeComputable.transport_encoding
    (inputMap := Subtype.val) (rawFunction := (swapLabelledSidesProgram.parallel swapLabelledSidesProgram).run)
    (function := SingleLeftDynamicInput.toRightState P)
    (fun _ => rfl) (fun _ => rfl) (swapLabelledSidesProgram.parallel swapLabelledSidesProgram).polytime

def singleLeftCompleteRightInputProgram :
    Program (SingleLeftDynamicInput P width) (SingleRightCompleteDynamicInput (swapPresentationSides P) width)
      (singleLeftDynamicInputBitEncoding P) (singleRightCompleteDynamicInputBitEncoding (swapPresentationSides P)) := by
  let Q := swapPresentationSides P
  let state := singleLeftToRightStateProgram (width := width) P
  let host := ((projectFirst CodeBits CodeBits).restrictInput).comp state
  let markers := (foreignMarkerProgram Q.palette).comp host
  exact (state.fanout markers).certifyOutput (by
    intro input
    exact foreignMarkerProgram_length Q.palette (swapLabelledSides input.val.1))

private theorem singleLeftCompleteRightInputProgram_val (input : SingleLeftDynamicInput P width) :
    ((singleLeftCompleteRightInputProgram P).run input).val =
      (input.toRightState P,
        List.replicate (foreignVertexCount (swapPresentationSides P).palette (swapLabelledSides input.val.1)) ()) := by
  change (input.toRightState P, (foreignMarkerProgram (swapPresentationSides P).palette).run
    (swapLabelledSides input.val.1)) = _
  rw [foreignMarkerProgram_eq_replicate]

def swapBackClosedCode (input : ClosedPaletteCode (swapPresentationSides P)) :
    ClosedPaletteCode P := by
  refine ⟨swapLabelledSides input.val, ?_, input.property.2⟩
  have plane := input.property.1.swapLabelledSides
  change PalettePlaneCode (swapPaletteSides (swapPresentationSides P).palette) _ at plane
  rw [swapPresentationSides_palette_swap] at plane
  exact plane

def swapBackClosedCodeProgram :
    Program (ClosedPaletteCode (swapPresentationSides P)) (ClosedPaletteCode P)
      (closedPaletteCodeRawBackedBitEncoding (swapPresentationSides P)) (closedPaletteCodeRawBackedBitEncoding P) where
  run := swapBackClosedCode P
  outputSize := PolynomialOutputSize.transport_encoding
    (inputMap := Subtype.val) (rawFunction := swapLabelledSidesProgram.run)
    (function := swapBackClosedCode P) (fun _ => rfl) (fun _ => rfl) swapLabelledSidesProgram.outputSize
  polytime := PolytimeComputable.transport_encoding
    (inputMap := Subtype.val) (rawFunction := swapLabelledSidesProgram.run)
    (function := swapBackClosedCode P) (fun _ => rfl) (fun _ => rfl) swapLabelledSidesProgram.polytime

/-- The complete standard-TM2 query writer for a supplied left
replacement, using the same source-field palette. -/
def singleLeftDynamicOfficialQueryProgram :
    Program (SingleLeftDynamicInput P width) (PlaneInput P)
      (singleLeftDynamicInputBitEncoding P) (planeInputBitEncoding P) :=
  ((recoverClosedPaletteInputOfficialProgram P).comp (swapBackClosedCodeProgram P)).comp
    ((singleRightCompleteSourceCodeProgram (swapPresentationSides P)).comp (singleLeftCompleteRightInputProgram P))

/-- Every left query row inherits a label from the host or the replacement. -/
theorem singleLeftDynamicOfficialQueryProgram_leftLabels
    (input : SingleLeftDynamicInput P width) (allowed : Bool × ℕ → Prop)
    (host : PaletteCodeUsesLabels allowed input.val.1)
    (gadget : PaletteCodeUsesLabels allowed input.val.2) :
    ∀ row ∈ ((singleLeftDynamicOfficialQueryProgram P).run input).val.left,
      allowed (false, row.label) := by
  let Q := swapPresentationSides P
  let forward := (singleLeftCompleteRightInputProgram P).run input
  let final := (singleRightCompleteSourceCodeProgram Q).run forward
  let flipped := swapBackClosedCode P final
  have hfinal : PaletteCodeUsesLabels (allowed ∘ swapPaletteLabelSide) final.val :=
    singleRightCompleteSourceCode_labels forward host.swap gadget.swap
  have hflipped : PaletteCodeUsesLabels allowed flipped.val := by
    intro vertex
    simpa [flipped, swapBackClosedCode, Function.comp_def, swapPaletteLabelSide] using hfinal.swap vertex
  exact hflipped.recover_left_rows flipped

/-- Pack a concrete closed host and its supplied actual left gadget.
The word contains neither a numeric arity claim nor a value table. -/
def singleLeftDynamicInputOfHost (short : Statement.Signature P.K d)
    (arity : short.arity = width)
    (host : ClosedPalettePlaneCode (P.palette.extend [short] []))
    (gadget : AdjoinedGadgetRealization P [short] [] width (false, P.palette.left.length)) :
    SingleLeftDynamicInput P width :=
  ⟨(host.code, gadget.gadget), ⟨short, arity, host.plane⟩, host.closed,
    gadget.plane, gadget.interfaceEq, gadget.boundary⟩

/-- The left-substitution host with side labels exchanged. -/
def swapLeftHost (short : Statement.Signature P.K d)
    (host : ClosedPalettePlaneCode (P.palette.extend [short] [])) :
    ClosedPalettePlaneCode ((swapPresentationSides P).palette.extend [] [short]) :=
  ⟨swapLabelledSides host.code, (swapPaletteSides_extend_left P short) ▸ host.plane.swapLabelledSides,
    host.closed⟩

private theorem swapLeftHost_diagramValue (short : Statement.Signature P.K d)
    (host : ClosedPalettePlaneCode (P.palette.extend [short] [])) :
    (swapLeftHost P short host).diagramValue = host.diagramValue := by
  unfold ClosedPalettePlaneCode.diagramValue
  change ((swapLabelledSides host.code).denote host.plane.wellFormed
    (closedPaletteSignature ((swapPresentationSides P).palette.extend [] [short]))).evaluate _ = _
  have same := swapLabelledSides_denote (P.palette.extend [short] []) host.code host.plane.wellFormed
  rw [swapPaletteSides_extend_left P short] at same
  exact congrArg (fun diagram => diagram.evaluate (fun port => Fin.elim0 (Fin.cast host.closed port))) same

/-- The supplied left gadget with its labels and boundary side
exchanged, while retaining its physical pairing and scalar. -/
def swapLeftRealization (short : Statement.Signature P.K d)
    (gadget : AdjoinedGadgetRealization P [short] [] width (false, P.palette.left.length)) :
    AdjoinedGadgetRealization (swapPresentationSides P) [] [short] width
      (true, (swapPresentationSides P).palette.right.length) where
  gadget := swapLabelledSides gadget.gadget
  plane := gadget.plane.swapLabelledSides
  interfaceEq := gadget.interfaceEq
  boundary := gadget.boundary.swapLabelledSides
  scalar := gadget.scalar
  scalar_ne_zero := gadget.scalar_ne_zero
  realizes := by
    intro ports
    rw [swapLabelledSides_denote P.palette gadget.gadget gadget.plane.wellFormed]
    have table := closedPaletteSignature_swapLabelledSides (P.palette.extend [short] [])
      width (false, P.palette.left.length)
    change closedPaletteSignature (swapPaletteSides (P.palette.extend [short] [])) width
      (true, (swapPresentationSides P).palette.right.length) =
      closedPaletteSignature (P.palette.extend [short] []) width (false, P.palette.left.length) at table
    rw [← swapPaletteSides_extend_left P short, table]
    exact gadget.realizes ports

private theorem swapBackClosedCode_value (host : ClosedPalettePlaneCode (swapPresentationSides P).palette) :
    let flipped := swapBackClosedCode P ⟨host.code, host.plane, host.closed⟩
    (d : P.K) ^ host.code.shape.circles * planarHolantTarget P (recoverClosedPaletteInput P flipped) =
      host.diagramValue := by
  let flipped := swapBackClosedCode P ⟨host.code, host.plane, host.closed⟩
  let left : ClosedPalettePlaneCode P.palette := ⟨flipped.val, flipped.property.1, flipped.property.2⟩
  have value : left.diagramValue = host.diagramValue := by
    unfold ClosedPalettePlaneCode.diagramValue
    change ((swapLabelledSides host.code).denote host.plane.wellFormed
      (closedPaletteSignature P.palette)).evaluate _ = _
    have same := swapLabelledSides_denote (swapPresentationSides P).palette host.code host.plane.wellFormed
    rw [swapPresentationSides_palette_swap P] at same
    exact congrArg (fun diagram => diagram.evaluate (fun port => Fin.elim0 (Fin.cast host.closed port))) same
  calc
    _ = left.diagramValue := (left.diagramValue_eq_recoveredInput P).symm
    _ = _ := value

/-- Inserting the supplied scalar-one, circle-free left gadget into
every occurrence preserves the exact closed host value. -/
theorem singleLeftDynamicOfficialQueryProgram_value (short : Statement.Signature P.K d)
    (arity : short.arity = width)
    (host : ClosedPalettePlaneCode (P.palette.extend [short] []))
    (gadget : AdjoinedGadgetRealization P [short] [] width (false, P.palette.left.length))
    (hostCircleFree : host.code.shape.circles = 0) (gadgetCircleFree : gadget.gadget.shape.circles = 0)
    (scalarOne : gadget.scalar = 1) :
    planarHolantTarget P ((singleLeftDynamicOfficialQueryProgram P).run
      (singleLeftDynamicInputOfHost P short arity host gadget)) = host.diagramValue := by
  let Q := swapPresentationSides P
  let rightHost := swapLeftHost P short host
  let rightGadget := swapLeftRealization P short gadget
  let input := singleLeftDynamicInputOfHost P short arity host gadget
  have received :
      (singleLeftCompleteRightInputProgram P).run input =
        singleRightCompleteInputOfHost Q short arity rightHost rightGadget := by
    apply Subtype.ext
    rw [singleLeftCompleteRightInputProgram_val P]
    rfl
  let final := singleRightMarkerFinal Q short arity rightGadget rightHost
  have written :
      (singleRightCompleteSourceCodeProgram Q).run ((singleLeftCompleteRightInputProgram P).run input) =
        (⟨final.code, final.plane, final.closed⟩ : ClosedPaletteCode Q) := by
    rw [received]
    exact Subtype.ext (singleRightCompleteSourceCodeOfHost_code Q short arity rightHost rightGadget)
  have circles : final.code.shape.circles = 0 := by
    have h := singleRightMarkerFinal_circles Q short arity rightGadget rightHost
    change final.code.shape.circles = host.code.shape.circles +
      foreignVertexCount Q.palette rightHost.code * gadget.gadget.shape.circles at h
    simpa only [hostCircleFree, gadgetCircleFree, Nat.mul_zero, Nat.zero_add] using h
  change planarHolantTarget P (recoverClosedPaletteInput P (swapBackClosedCode P
    ((singleRightCompleteSourceCodeProgram Q).run ((singleLeftCompleteRightInputProgram P).run input)))) = _
  rw [written]
  have hfinal := swapBackClosedCode_value P final
  dsimp only at hfinal
  rw [circles, pow_zero, one_mul] at hfinal
  rw [hfinal]
  have hvalue := singleRightMarkerFinal_value Q short arity rightGadget rightHost
  change final.diagramValue = gadget.scalar ^ (foreignVertexCount Q.palette rightHost.code) *
    rightHost.diagramValue at hvalue
  rw [hvalue, scalarOne, one_pow, one_mul]
  exact swapLeftHost_diagramValue P short host

end

end SymPlGH.Bridge
