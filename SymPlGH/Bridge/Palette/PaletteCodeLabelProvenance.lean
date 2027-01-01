module

public import SymPlGH.Bridge.SingleRightDynamicOfficialWriter
public import SymPlGH.Bridge.Palette.PaletteLabelSideSwap

/-!
# Vertex label provenance through dynamic gadget insertion

Every output label comes from a surviving host vertex or a vertex
of the actual replacement. Closing boundaries preserves those labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.LabelledCode
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev PaletteCodeLabelProvenance.Code := LabelledCode (fun _ => Bool × ℕ)
open PaletteCodeLabelProvenance

/-- All the vertices of an encoded diagram use labels in the supplied set. -/
def PaletteCodeUsesLabels (allowed : Bool × ℕ → Prop) (code : Code) : Prop :=
  ∀ v : Fin code.shape.vertexCount, allowed (code.signatureCode v)

namespace PaletteCodeUsesLabels

variable {allowed : Bool × ℕ → Prop}

/-- A restriction on labels is equivalent to the corresponding
restriction on their literal encoded words. -/
theorem encodedWords_iff (code : Code) :
    PaletteCodeUsesLabels allowed code ↔
      ∀ word ∈ LabelledCode.encodedWords closedVertexLabelEncoding code,
        ∃ label, (closedVertexLabelEncoding 0).encode label = word ∧ allowed label := by
  constructor
  · intro uses word appears
    obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp appears
    exact ⟨code.signatureCode vertex, rfl, uses vertex⟩
  · intro uses vertex
    let bits := closedVertexLabelEncoding 0
    obtain ⟨label, sameWord, allowedLabel⟩ :=
      uses (bits.encode (code.signatureCode vertex)) (List.mem_ofFn.mpr ⟨vertex, rfl⟩)
    have sameLabel : label = code.signatureCode vertex := by
      change bits.encode label = bits.encode (code.signatureCode vertex) at sameWord
      have same := congrArg bits.decode sameWord
      exact Option.some.inj (by simpa only [bits.decode_encode] using same)
    exact sameLabel ▸ allowedLabel

private theorem castLabel {m n : ℕ} (h : m = n) (label : Bool × ℕ) :
    cast (congrArg (fun _ : ℕ => Bool × ℕ) h) label = label := by
  cases h
  rfl

/-- The disjoint union of two codes using allowed labels uses allowed labels. -/
theorem union {first second : Code}
    (hfirst : PaletteCodeUsesLabels allowed first)
    (hsecond : PaletteCodeUsesLabels allowed second) :
    PaletteCodeUsesLabels allowed (LabelledCode.disjointUnionDependent first second) := by
  intro v
  refine Fin.addCases ?_ ?_ v
  · intro u
    simpa [LabelledCode.disjointUnionDependent, castLabel] using hfirst u
  · intro u
    simpa [LabelledCode.disjointUnionDependent, castLabel] using hsecond u

/-- Excising a vertex keeps a code within the allowed labels. -/
theorem excise (input : ValidVertexExcisionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteCodeUsesLabels allowed input.code) :
    PaletteCodeUsesLabels allowed (LabelledCode.exciseDependent input) := by
  intro v
  let old := ((input.code.shape.survivingVertexEquiv input.removed).symm v).val
  simpa [LabelledCode.exciseDependent, old, castLabel] using hhost old

/-- Interface gluing of a code using allowed labels uses allowed labels. -/
theorem glue (input : ValidInterfaceGlueInputDependent (fun _ => Bool × ℕ))
    (hcode : PaletteCodeUsesLabels allowed ⟨input.shapeInput.input.code, input.signatureCode⟩) :
    PaletteCodeUsesLabels allowed (LabelledCode.glueInterfaceDependent input) := by
  intro v
  let old := Fin.cast input.shapeInput.input.glueInterface_vertexCount v
  simpa [LabelledCode.glueInterfaceDependent, old, castLabel] using hcode old

/-- Inserting a gadget into a host, both using allowed labels, gives a code using allowed labels. -/
theorem insert (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteCodeUsesLabels allowed input.host)
    (hgadget : PaletteCodeUsesLabels allowed input.gadget) :
    PaletteCodeUsesLabels allowed (LabelledCode.insertOrientedDependent input) := by
  apply glue
  exact union (excise input.hostExcision hhost)
    (show PaletteCodeUsesLabels allowed (LabelledCode.reverseBoundaryDependent input.gadget)
      from hgadget)

/-- Swapping the sides of a code using allowed labels gives a code using the side-swapped labels. -/
theorem swap {code : Code} (hcode : PaletteCodeUsesLabels allowed code) :
    PaletteCodeUsesLabels (allowed ∘ swapPaletteLabelSide) (swapLabelledSides code) := by
  intro v
  simpa [Function.comp_def, swapPaletteLabelSide] using hcode v

/-- Every left row recovered from a closed palette code within the allowed labels has an allowed
    label. -/
theorem recover_left_rows {d : ℕ} {P : Presentation d}
    (input : ClosedPaletteCode P) (hcode : PaletteCodeUsesLabels allowed input.val) :
    ∀ row ∈ (recoverClosedPaletteInput P input).val.left, allowed (false, row.label) := by
  intro row appears
  change row ∈ List.ofFn (fun index =>
    recoverFalseRow input.val ((labelledSideVertexEquiv input.val false).symm index)) at appears
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp appears
  let v := (labelledSideVertexEquiv input.val false).symm index
  change allowed (false, (input.val.signatureCode v.val).2)
  have side : (input.val.signatureCode v.val).1 = false := v.property
  have rowLabel : (false, (input.val.signatureCode v.val).2) = input.val.signatureCode v.val :=
    Prod.ext side.symm rfl
  exact rowLabel ▸ hcode v.val

/-- An official host keeps the input labels on their original shores. -/
theorem closed_host_left_labels {d : ℕ} {P : Presentation d} {accept : ℕ → Prop}
    (input : PlaneInput P) (left : ∀ row ∈ input.val.left, accept row.label) :
    PaletteCodeUsesLabels (fun label => label.1 = false → accept label.2)
      (closedLabelledPlaneInput P input) := by
  intro vertex
  change (closedVertexLabel input.val vertex).1 = false →
    accept (closedVertexLabel input.val vertex).2
  refine Fin.addCases ?_ ?_ vertex
  · intro v _
    have hrow := left (input.val.left.get v) (List.get_mem _ _)
    simpa only [closedVertexLabel_left] using hrow
  · intro v
    simp only [closedVertexLabel_right, Bool.true_eq_false, false_implies]

end PaletteCodeUsesLabels

variable {d width : ℕ} {P : Presentation d} {allowed : Bool × ℕ → Prop}

/-- A step of the dynamic state keeps the host within the allowed labels. -/
theorem singleRightDynamicState_step_hostLabels (state : SingleRightDynamicState P width)
    (host : PaletteCodeUsesLabels allowed state.val.1)
    (gadget : PaletteCodeUsesLabels allowed state.val.2) :
    PaletteCodeUsesLabels allowed state.step.val.1 := by
  classical
  by_cases positive : 0 < foreignVertexCount P.palette state.val.1
  · simp only [SingleRightDynamicState.step, dite_eq_left positive]
    rw [singleRightPositiveInsertionProgram_run]
    exact PaletteCodeUsesLabels.insert _ host gadget
  · simpa only [SingleRightDynamicState.step, dite_eq_right positive] using host

/-- A step of the dynamic state keeps the gadget code. -/
theorem singleRightDynamicState_step_gadgetCode (state : SingleRightDynamicState P width) :
    state.step.val.2 = state.val.2 := by
  classical
  by_cases positive : 0 < foreignVertexCount P.palette state.val.1
  · simp only [SingleRightDynamicState.step, dite_eq_left positive]
  · simp only [SingleRightDynamicState.step, dite_eq_right positive]

private theorem rightStateAfter_hostLabels (state : SingleRightDynamicState P width)
    (markers : List Unit)
    (host : PaletteCodeUsesLabels allowed state.val.1)
    (gadget : PaletteCodeUsesLabels allowed state.val.2) :
    PaletteCodeUsesLabels allowed
      (stateAfter (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
        state markers).val.1 := by
  induction markers generalizing state with
  | nil => exact host
  | cons marker rest ih =>
    exact ih state.step (singleRightDynamicState_step_hostLabels state host gadget)
      (singleRightDynamicState_step_gadgetCode state ▸ gadget)

/-- The complete paid fold uses only labels inherited from the two input codes. -/
theorem singleRightCompleteSourceCode_labels (input : SingleRightCompleteDynamicInput P width)
    (host : PaletteCodeUsesLabels allowed input.val.1.val.1)
    (gadget : PaletteCodeUsesLabels allowed input.val.1.val.2) :
    PaletteCodeUsesLabels allowed ((singleRightCompleteSourceCodeProgram P).run input).val := by
  change PaletteCodeUsesLabels allowed ((singleRightDynamicFoldProgram P).run input.val).val.1
  exact rightStateAfter_hostLabels input.val.1 input.val.2 host gadget

end SymPlGH.Bridge
