module

public import SymPlGH.Bridge.SingleRightDynamicSelectedStep
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Encoded dynamic host for fixed-width right rows

The short signature may depend on a public source and an interpolation
node. It is carried only by an erased existence proof; the encoded state
contains the complete host and actual right-boundary gadget codes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Encoding

abbrev SingleRightDynamicHostState.C := LabelledCode (fun _ => Bool × ℕ)
open SingleRightDynamicHostState

/-- The dynamic host state for right rows of a fixed width. -/
abbrev SingleRightDynamicState {d : ℕ} (P : Presentation d) (width : ℕ) :=
  { pair : C × C //
    (∃ short : Statement.Signature P.K d,
      short.arity = width ∧
        PalettePlaneCode (P.palette.extend [] [short]) pair.1) ∧
    pair.1.shape.boundaryCount = 0 ∧
    PalettePlaneCode P.palette pair.2 ∧
    pair.2.shape.boundaryCount = width ∧
    BoundaryMeetsSide pair.2 true }

/-- The bit encoding of `SingleRightDynamicState P width`. -/
noncomputable def singleRightDynamicStateBitEncoding
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    BitEncoding (SingleRightDynamicState P width) :=
  BitEncoding.restrict
    (prodBitEncoding closedLabelledRawBackedBitEncoding
      closedLabelledRawBackedBitEncoding)
    (fun pair =>
      (∃ short : Statement.Signature P.K d,
        short.arity = width ∧
          PalettePlaneCode (P.palette.extend [] [short]) pair.1) ∧
      pair.1.shape.boundaryCount = 0 ∧
      PalettePlaneCode P.palette pair.2 ∧
      pair.2.shape.boundaryCount = width ∧
      BoundaryMeetsSide pair.2 true)

/-- The selected host and supplied actual gadget satisfy the structural
checks of the costed positive insertion program. -/
noncomputable def SingleRightDynamicState.toPositive
    {d : ℕ} {P : Presentation d} {width : ℕ}
    (state : SingleRightDynamicState P width)
    (hpositive : 0 < foreignVertexCount P.palette state.val.1) :
    SingleRightPositiveInsertionInput P width := by
  let short := Classical.choose state.property.1
  have hdata := Classical.choose_spec state.property.1
  have hplane := hdata.2
  refine ⟨state.val, hplane.wellFormed, hpositive, ?_,
    state.property.2.2.1.wellFormed,
    state.property.2.2.2.1⟩
  intro vertex hforeign
  exact (single_right_singleton_foreign_label P short hdata.1
    _ _ (hplane.colorConsistent.1 vertex) hforeign).1

/-- One guarded semantic insertion; the zero-foreign branch is the
identity. The same erased short signature witnesses the next state. -/
noncomputable def SingleRightDynamicState.step
    {d : ℕ} {P : Presentation d} {width : ℕ}
    (state : SingleRightDynamicState P width) :
    SingleRightDynamicState P width := by
  classical
  by_cases hpositive : 0 < foreignVertexCount P.palette state.val.1
  · let input := state.toPositive hpositive
    let checked := input.selectedComponents.toChecked
    let newHost := (singleRightPositiveInsertionProgram P).run input
    let short := Classical.choose state.property.1
    have hdata := Classical.choose_spec state.property.1
    have hhost := hdata.2
    have hgadgetExtended : PalettePlaneCode
        (P.palette.extend [] [short]) state.val.2 :=
      { wellFormed := state.property.2.2.1.wellFormed
        planar := state.property.2.2.1.planar
        colorConsistent :=
          ⟨PaletteSupported.extend P.palette [] [short]
              state.val.2 state.property.2.2.1.colorConsistent.1,
            state.property.2.2.1.colorConsistent.2⟩ }
    have hforeign := firstForeignVertex_foreign
      P.palette state.val.1 hpositive
    have hlabel := (single_right_singleton_foreign_label P short
      hdata.1 _
      (state.val.1.signatureCode
        (firstForeignVertex P.palette state.val.1 hpositive))
      (hhost.colorConsistent.1
        (firstForeignVertex P.palette state.val.1 hpositive))
      hforeign).2
    have hboundary : BoundaryMeetsSide checked.gadget
        (checked.host.signatureCode checked.removed).1 := by
      change BoundaryMeetsSide state.val.2
        (state.val.1.signatureCode
          (firstForeignVertex P.palette state.val.1 hpositive)).1
      rw [hlabel]
      exact state.property.2.2.2.2
    have hnew := PalettePlaneCode.insertOrientedDependent_closed
      (P.palette.extend [] [short]) checked hhost hgadgetExtended
      state.property.2.1 hboundary
    have hnewPlane : PalettePlaneCode
        (P.palette.extend [] [short]) newHost := by
      change PalettePlaneCode (P.palette.extend [] [short])
        (LabelledCode.insertOrientedDependent checked)
      exact hnew.1
    have hnewClosed : newHost.shape.boundaryCount = 0 := by
      change (LabelledCode.insertOrientedDependent checked).shape.boundaryCount = 0
      exact hnew.2
    exact ⟨(newHost, state.val.2),
      ⟨short, hdata.1, hnewPlane⟩,
      hnewClosed,
      state.property.2.2.1,
      state.property.2.2.2.1,
      state.property.2.2.2.2⟩
  · exact state

/-- One step of the dynamic host decreases the number of foreign vertices by one. -/
theorem SingleRightDynamicState.step_foreignCount
    {d : ℕ} {P : Presentation d} {width : ℕ}
    (state : SingleRightDynamicState P width) :
    foreignVertexCount P.palette state.step.val.1 =
      foreignVertexCount P.palette state.val.1 - 1 := by
  classical
  by_cases hpositive : 0 < foreignVertexCount P.palette state.val.1
  · have hcount :=
      singleRightPositiveInsertionProgram_count_add_one P
        (state.toPositive hpositive)
        state.property.2.2.1.colorConsistent.1
    change foreignVertexCount P.palette
      ((singleRightPositiveInsertionProgram P).run
        (state.toPositive hpositive)) + 1 =
        foreignVertexCount P.palette state.val.1 at hcount
    rw [show state.step.val.1 =
      (singleRightPositiveInsertionProgram P).run
        (state.toPositive hpositive) by
          simp [SingleRightDynamicState.step, hpositive]]
    omega
  · have hzero : foreignVertexCount P.palette state.val.1 = 0 := by omega
    simp [SingleRightDynamicState.step, hzero]

/-- A positive guarded insertion retains the host circles and adds
exactly the circles already present in the physical gadget. -/
theorem SingleRightDynamicState.step_circles
    {d : ℕ} {P : Presentation d} {width : ℕ}
    (state : SingleRightDynamicState P width)
    (hpositive : 0 < foreignVertexCount P.palette state.val.1) :
    state.step.val.1.shape.circles =
      state.val.1.shape.circles + state.val.2.shape.circles := by
  let input := state.toPositive hpositive
  let checked := input.selectedComponents.toChecked
  let short := Classical.choose state.property.1
  have hdata := Classical.choose_spec state.property.1
  have hhost := hdata.2
  have hgadgetExtended : PaletteColorConsistent
      (P.palette.extend [] [short]) state.val.2 :=
    ⟨PaletteSupported.extend P.palette [] [short]
        state.val.2 state.property.2.2.1.colorConsistent.1,
      state.property.2.2.1.colorConsistent.2⟩
  have hforeign := firstForeignVertex_foreign
    P.palette state.val.1 hpositive
  have hlabel := (single_right_singleton_foreign_label P short
    hdata.1 _
    (state.val.1.signatureCode
      (firstForeignVertex P.palette state.val.1 hpositive))
    (hhost.colorConsistent.1
      (firstForeignVertex P.palette state.val.1 hpositive))
    hforeign).2
  have hboundary : BoundaryMeetsSide checked.gadget
      (checked.host.signatureCode checked.removed).1 := by
    change BoundaryMeetsSide state.val.2
      (state.val.1.signatureCode
        (firstForeignVertex P.palette state.val.1 hpositive)).1
    rw [hlabel]
    exact state.property.2.2.2.2
  rw [show state.step.val.1 =
      (singleRightPositiveInsertionProgram P).run input by
        simp [SingleRightDynamicState.step, hpositive, input]]
  change (LabelledCode.insertOrientedDependent checked).shape.circles = _
  exact insertOrientedDependent_circles_closedHost
    (P.palette.extend [] [short]) checked
    hhost.colorConsistent hgadgetExtended
    state.property.2.1 hboundary

/-- A fixed actual replacement gives a well-formed dynamic encoded
state; its tensor law is used separately for value accounting. -/
noncomputable def singleRightDynamicStateOfHost
    {d : ℕ} (P : Presentation d) {width : ℕ}
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length)) :
    SingleRightDynamicState P width :=
  ⟨(host.code, gadget.gadget),
    ⟨short, hwidth, host.plane⟩,
    host.closed,
    gadget.plane,
    gadget.interfaceEq,
    gadget.boundary⟩

/-- The state of a host pairs its code with the gadget. -/
@[simp] theorem singleRightDynamicStateOfHost_code
    {d : ℕ} (P : Presentation d) {width : ℕ}
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length)) :
    (singleRightDynamicStateOfHost P short hwidth host gadget).val =
      (host.code, gadget.gadget) := rfl

end SymPlGH.Bridge
