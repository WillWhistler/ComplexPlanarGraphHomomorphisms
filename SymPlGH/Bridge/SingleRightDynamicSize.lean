module

public import SymPlGH.Bridge.SingleRightDynamicCodeAgreement
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionEncodingSize
public import SymPlGH.Bridge.Gadget.GadgetGuardedBitSize
public import SymPlGH.Diagram.CodeGlueFoldSize

/-!
# Size of dynamic short-row insertion prefixes

The shape tables grow linearly with the number of inserted physical
gadgets. The circle counter is binary; its bit size is bounded from
the actual gadget's circle word, including when that count is large.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Encoding

variable {d : ℕ} {width : ℕ} (P : Presentation d)

private theorem SingleRightDynamicState.step_gadget
    (state : SingleRightDynamicState P width) :
    state.step.val.2 = state.val.2 := by
  unfold SingleRightDynamicState.step
  split_ifs <;> rfl

private theorem SingleRightDynamicState.step_vertexCount_le
    (state : SingleRightDynamicState P width) :
    state.step.val.1.shape.vertexCount ≤
      state.val.1.shape.vertexCount +
        state.val.2.shape.vertexCount := by
  by_cases hpositive : 0 <
      foreignVertexCount P.palette state.val.1
  · let input := state.toPositive hpositive
    let checked := input.selectedComponents.toChecked
    rw [show state.step.val.1 =
      (singleRightPositiveInsertionProgram P).run input by
        simp [SingleRightDynamicState.step, hpositive, input]]
    change
      (LabelledCode.insertOrientedDependent checked).shape.vertexCount ≤
        checked.host.shape.vertexCount +
          checked.gadget.shape.vertexCount
    rw [LabelledCode.insertOrientedDependent_shape,
      ShapeCode.substituteReversedBoundary_vertexCount]
    omega
  · simp [SingleRightDynamicState.step, hpositive]

private theorem SingleRightDynamicState.step_flagCount_le
    (state : SingleRightDynamicState P width) :
    state.step.val.1.shape.flag_count ≤
      state.val.1.shape.flag_count +
        state.val.2.shape.flag_count := by
  by_cases hpositive : 0 <
      foreignVertexCount P.palette state.val.1
  · let input := state.toPositive hpositive
    let checked := input.selectedComponents.toChecked
    rw [show state.step.val.1 =
      (singleRightPositiveInsertionProgram P).run input by
        simp [SingleRightDynamicState.step, hpositive, input]]
    change
      (LabelledCode.insertOrientedDependent checked).shape.flag_count ≤
        checked.host.shape.flag_count +
          checked.gadget.shape.flag_count
    rw [LabelledCode.insertOrientedDependent_shape,
      ShapeCode.substituteReversedBoundary_flagCount]
    omega
  · simp [SingleRightDynamicState.step, hpositive]

private theorem SingleRightDynamicState.step_circleCount_le
    (state : SingleRightDynamicState P width) :
    state.step.val.1.shape.circles ≤
      state.val.1.shape.circles +
        state.val.2.shape.circles + 2 := by
  by_cases hpositive : 0 <
      foreignVertexCount P.palette state.val.1
  · rw [state.step_circles hpositive]
    omega
  · simp [SingleRightDynamicState.step, hpositive]
    omega

noncomputable abbrev dynamicStateAfter
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) : SingleRightDynamicState P width :=
  stateAfter
    (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
    initial markers

private theorem dynamicStateAfter_gadget
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    (dynamicStateAfter P initial markers).val.2 =
      initial.val.2 := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      change (dynamicStateAfter P initial.step rest).val.2 = _
      rw [ih, initial.step_gadget P]

private theorem dynamicStateAfter_vertexCount_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    (dynamicStateAfter P initial markers).val.1.shape.vertexCount ≤
      initial.val.1.shape.vertexCount +
        markers.length * initial.val.2.shape.vertexCount := by
  induction markers generalizing initial with
  | nil => simp [dynamicStateAfter, stateAfter]
  | cons marker rest ih =>
      have htail := ih initial.step
      have hstep := initial.step_vertexCount_le P
      have hstepGadget := initial.step_gadget P
      change (dynamicStateAfter P initial.step rest).val.1.shape.vertexCount ≤
        initial.val.1.shape.vertexCount +
          (rest.length + 1) * initial.val.2.shape.vertexCount
      rw [hstepGadget] at htail
      nlinarith

private theorem dynamicStateAfter_flagCount_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    (dynamicStateAfter P initial markers).val.1.shape.flag_count ≤
      initial.val.1.shape.flag_count +
        markers.length * initial.val.2.shape.flag_count := by
  induction markers generalizing initial with
  | nil => simp [dynamicStateAfter, stateAfter]
  | cons marker rest ih =>
      have htail := ih initial.step
      have hstep := initial.step_flagCount_le P
      have hstepGadget := initial.step_gadget P
      change (dynamicStateAfter P initial.step rest).val.1.shape.flag_count ≤
        initial.val.1.shape.flag_count +
          (rest.length + 1) * initial.val.2.shape.flag_count
      rw [hstepGadget] at htail
      nlinarith

private theorem dynamicStateAfter_circleCount_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    (dynamicStateAfter P initial markers).val.1.shape.circles ≤
      initial.val.1.shape.circles +
        markers.length * (initial.val.2.shape.circles + 2) := by
  induction markers generalizing initial with
  | nil => simp [dynamicStateAfter, stateAfter]
  | cons marker rest ih =>
      have htail := ih initial.step
      have hstep := initial.step_circleCount_le P
      have hstepGadget := initial.step_gadget P
      change (dynamicStateAfter P initial.step rest).val.1.shape.circles ≤
        initial.val.1.shape.circles +
          (rest.length + 1) * (initial.val.2.shape.circles + 2)
      rw [hstepGadget] at htail
      nlinarith

private theorem dynamicStateAfter_circleBits_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    natBitEncoding.size
        (dynamicStateAfter P initial markers).val.1.shape.circles ≤
      natBitEncoding.size initial.val.1.shape.circles +
        markers.length +
        natBitEncoding.size initial.val.2.shape.circles + 4 := by
  have hcircle := dynamicStateAfter_circleCount_le P initial markers
  have hadd := SymPlGH.natBitEncoding_size_add_le
    initial.val.1.shape.circles
    (markers.length * (initial.val.2.shape.circles + 2))
  have hmul := SymPlGH.natBitEncoding_size_mul_le
    markers.length (initial.val.2.shape.circles + 2)
  have htwo := SymPlGH.natBitEncoding_size_add_le
    initial.val.2.shape.circles 2
  have hmarkers : natBitEncoding.size markers.length ≤
      markers.length := by
    simpa only [natBitEncoding_size_eq_natSize] using
      natSize_le_self markers.length
  have hsizeTwo : natBitEncoding.size 2 = 2 := by decide
  exact (natBitEncoding_size_mono hcircle).trans (by omega)

private theorem dynamicState_shapeTableItems_eq
    (state : SingleRightDynamicState P width) :
    shapeTableItems state.val.1 =
      state.val.1.shape.vertexCount +
        2 * state.val.1.shape.flag_count := by
  obtain ⟨short, _, hplane⟩ := state.property.1
  let host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]) :=
    ⟨state.val.1, hplane, state.property.2.1⟩
  exact host.shapeTableItems_eq

private theorem dynamicState_initial_shapeBudget
    (state : SingleRightDynamicState P width) :
    shapeTableItems state.val.1 +
      natBitEncoding.size state.val.1.shape.circles ≤
    4 * ShapeCode.rawBackedBitEncoding.size
      state.val.1.shape := by
  obtain ⟨short, _, hplane⟩ := state.property.1
  let host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]) :=
    ⟨state.val.1, hplane, state.property.2.1⟩
  exact host.shapeTableItems_add_circleBits_le_rawShape

private theorem dynamicState_gadget_items_le_rawShape
    (state : SingleRightDynamicState P width) :
    state.val.2.shape.vertexCount +
      2 * state.val.2.shape.flag_count ≤
    3 * ShapeCode.rawBackedBitEncoding.size
      state.val.2.shape := by
  let shape := state.val.2.shape
  have hsize := RawShapeCode.ofShapeCode_tablesWellSized shape
  have hvertex : shape.vertexCount ≤
      ShapeCode.rawBackedBitEncoding.size shape :=
    hsize.vertexCount_le_bitSize
  have hflags : shape.flag_count ≤
      ShapeCode.rawBackedBitEncoding.size shape :=
    hsize.flagCount_le_bitSize
  change shape.vertexCount + 2 * shape.flag_count ≤
    3 * ShapeCode.rawBackedBitEncoding.size shape
  omega

private theorem dynamicStateAfter_shapeTableItems_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    shapeTableItems
        (dynamicStateAfter P initial markers).val.1 ≤
      shapeTableItems initial.val.1 +
        markers.length *
          (initial.val.2.shape.vertexCount +
            2 * initial.val.2.shape.flag_count) := by
  have hvertex := dynamicStateAfter_vertexCount_le P initial markers
  have hflags := dynamicStateAfter_flagCount_le P initial markers
  rw [dynamicState_shapeTableItems_eq P,
    dynamicState_shapeTableItems_eq P]
  nlinarith

private theorem shapeRawBits_le_labelledRawBits
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    ShapeCode.rawBackedBitEncoding.size code.shape ≤
      closedLabelledRawBackedBitEncoding.size code := by
  have hsize := LabelledCode.rawBackedBitEncoding_size
    closedVertexLabelEncoding code
  change closedLabelledRawBackedBitEncoding.size code =
    2 * ShapeCode.rawBackedBitEncoding.size code.shape + 1 +
    (finitePiBitEncoding
      (fun vertex : Fin code.shape.vertexCount =>
        closedVertexLabelEncoding (code.shape.arity vertex))).size
      code.signatureCode at hsize
  omega

private theorem dynamicState_gadget_circleBits_le
    (state : SingleRightDynamicState P width) :
    natBitEncoding.size state.val.2.shape.circles ≤
      closedLabelledRawBackedBitEncoding.size state.val.2 := by
  let raw := RawShapeCode.ofShapeCode state.val.2.shape
  have hcircle : natBitEncoding.size state.val.2.shape.circles ≤
      ShapeCode.rawBackedBitEncoding.size state.val.2.shape := by
    change natBitEncoding.size raw.circles ≤
      RawShapeCode.bitEncoding.size raw
    exact RawShapeCode.circles_bitSize_le raw
  exact hcircle.trans (shapeRawBits_le_labelledRawBits state.val.2)

private theorem dynamicStateAfter_shapeBitSize_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    ShapeCode.bitEncoding.size
        (dynamicStateAfter P initial markers).val.1.shape ≤
      1000 * (20 *
        (ShapeCode.rawBackedBitEncoding.size initial.val.1.shape +
          closedLabelledRawBackedBitEncoding.size initial.val.2 +
          markers.length + 1) ^ 2) ^ 3 := by
  let final := dynamicStateAfter P initial markers
  let a := ShapeCode.rawBackedBitEncoding.size initial.val.1.shape
  let b := closedLabelledRawBackedBitEncoding.size initial.val.2
  let m := markers.length
  let x := a + b + m + 1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have ha : a ≤ x := by dsimp [x]; omega
  have hb : b ≤ x := by dsimp [x]; omega
  have hm : m ≤ x := by dsimp [x]; omega
  have hmb : m * b ≤ x ^ 2 := by
    calc
      m * b ≤ x * x := Nat.mul_le_mul hm hb
      _ = x ^ 2 := by ring
  have hxpow : x ≤ x ^ 2 := by nlinarith
  have htable := dynamicStateAfter_shapeTableItems_le P initial markers
  have hcircle := dynamicStateAfter_circleBits_le P initial markers
  have hinitial := dynamicState_initial_shapeBudget P initial
  have hgadget := dynamicState_gadget_items_le_rawShape P initial
  have hgadgetRaw := shapeRawBits_le_labelledRawBits initial.val.2
  have hgadgetCircle := dynamicState_gadget_circleBits_le P initial
  have hbudget :
      shapeTableItems final.val.1 +
        natBitEncoding.size final.val.1.shape.circles + 1 ≤
      20 * x ^ 2 := by
    dsimp [a, b, m, x] at *
    nlinarith
  have hshape := ShapeCode.bitEncoding_size_le_cubic_tableBits
    final.val.1.shape
  calc
    _ ≤ 1000 * (shapeTableItems final.val.1 +
          natBitEncoding.size final.val.1.shape.circles + 1) ^ 3 := by
      simpa only [shapeTableItems] using hshape
    _ ≤ 1000 * (20 * x ^ 2) ^ 3 := by gcongr

/-- A coefficient depending only on the fixed source palette. -/
def singleRightDynamicHostSizeCoefficient : ℕ :=
  2001 *
    ((2 * (P.palette.left.length + P.palette.right.length + 7) + 5) *
      (1000 * 20 ^ 3 + 1) + 1) ^ 3

private theorem dynamicStateAfter_hostRawBitSize_le
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    closedLabelledRawBackedBitEncoding.size
        (dynamicStateAfter P initial markers).val.1 ≤
      singleRightDynamicHostSizeCoefficient P *
        (ShapeCode.rawBackedBitEncoding.size initial.val.1.shape +
          closedLabelledRawBackedBitEncoding.size initial.val.2 +
          markers.length + 1) ^ 18 := by
  let final := dynamicStateAfter P initial markers
  let x := ShapeCode.rawBackedBitEncoding.size initial.val.1.shape +
    closedLabelledRawBackedBitEncoding.size initial.val.2 +
    markers.length + 1
  let L := 2 * (P.palette.left.length + P.palette.right.length + 7) + 5
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hx6 : 1 ≤ x ^ 6 := Nat.one_le_pow 6 x hx
  obtain ⟨short, _, hplane⟩ := final.property.1
  let palette := P.palette.extend [] [short]
  have hlabelBound : palette.left.length + palette.right.length + 6 =
      P.palette.left.length + P.palette.right.length + 7 := by
    simp [palette, Palette.extend]
    omega
  have hlinear := LabelledCode.bitEncoding_size_le_linear_shape
    closedVertexLabelEncoding final.val.1
      (palette.left.length + palette.right.length + 6)
      (fun vertex => closedVertexLabel_size_le_of_supported
        palette final.val.1 hplane.colorConsistent.1 vertex)
  have hshape := dynamicStateAfter_shapeBitSize_le P initial markers
  have hshape' :
      ShapeCode.bitEncoding.size final.val.1.shape ≤
        (1000 * 20 ^ 3) * x ^ 6 := by
    calc
      _ ≤ 1000 * (20 * x ^ 2) ^ 3 := hshape
      _ = (1000 * 20 ^ 3) * x ^ 6 := by ring
  have hdirect :
      closedLabelledBitEncoding.size final.val.1 ≤
        (L * (1000 * 20 ^ 3 + 1)) * x ^ 6 := by
    rw [hlabelBound] at hlinear
    change closedLabelledBitEncoding.size final.val.1 ≤
      L * (ShapeCode.bitEncoding.size final.val.1.shape + 1)
      at hlinear
    calc
      _ ≤ L * (ShapeCode.bitEncoding.size final.val.1.shape + 1) :=
        hlinear
      _ ≤ L * ((1000 * 20 ^ 3) * x ^ 6 + 1) := by gcongr
      _ ≤ (L * (1000 * 20 ^ 3 + 1)) * x ^ 6 := by
        nlinarith
  have hraw := LabelledCode.rawBacked_size_le_direct_cubic
    closedVertexLabelEncoding final.val.1
  change closedLabelledRawBackedBitEncoding.size final.val.1 ≤
    2001 * (closedLabelledBitEncoding.size final.val.1 + 1) ^ 3
    at hraw
  calc
    _ ≤ 2001 * (closedLabelledBitEncoding.size final.val.1 + 1) ^ 3 :=
      hraw
    _ ≤ 2001 * ((L * (1000 * 20 ^ 3 + 1) + 1) * x ^ 6) ^ 3 := by
      gcongr
      nlinarith
    _ = singleRightDynamicHostSizeCoefficient P * x ^ 18 := by
      simp only [singleRightDynamicHostSizeCoefficient, L,
        mul_pow, ← pow_mul, mul_assoc]

/-- One marker pays for one guarded dynamic insertion. -/
noncomputable def singleRightDynamicMarkedStepProgram :
    Structured.Program
      (SingleRightDynamicState P width × Unit)
      (SingleRightDynamicState P width)
      (stepInputEncoding (singleRightDynamicStateBitEncoding P width)
        unitBitEncoding)
      (singleRightDynamicStateBitEncoding P width) :=
  (singleRightDynamicGuardedStepProgram P width).comp
    (Structured.projectFirst
      (singleRightDynamicStateBitEncoding P width) unitBitEncoding)

/-- The marked step program performs one step. -/
@[simp] theorem singleRightDynamicMarkedStepProgram_run
    (input : SingleRightDynamicState P width × Unit) :
    (singleRightDynamicMarkedStepProgram P).run input =
      input.1.step := rfl

private theorem singleRightDynamicState_size
    (state : SingleRightDynamicState P width) :
    (singleRightDynamicStateBitEncoding P width).size state =
      2 * closedLabelledRawBackedBitEncoding.size state.val.1 + 1 +
        closedLabelledRawBackedBitEncoding.size state.val.2 := by
  change (prodBitEncoding closedLabelledRawBackedBitEncoding
    closedLabelledRawBackedBitEncoding).size state.val = _
  exact prodBitEncoding_size _ _ _

/-- Every prefix state of the dynamic insertion fold has a fixed
degree-eighteen size bound in the complete input word. -/
theorem singleRightDynamicStep_prefixBound :
    IntermediateStateSizeBound
      (singleRightDynamicStateBitEncoding P width)
      unitBitEncoding
      (singleRightDynamicMarkedStepProgram P).run
      (monomialMajorant
        (2 * singleRightDynamicHostSizeCoefficient P + 2) 18) := by
  intro initial entries consumed remaining hsplit
  let S := singleRightDynamicStateBitEncoding P width
  let N := (inputEncoding S unitBitEncoding).size (initial, entries)
  let q := (N + 1) ^ 18
  let H := singleRightDynamicHostSizeCoefficient P
  let current := dynamicStateAfter P initial consumed
  have hrun :
      stateAfter (singleRightDynamicMarkedStepProgram P).run
          initial consumed = current := by
    rfl
  have hinput : N =
      2 * S.size initial + 1 +
        (listBitEncoding unitBitEncoding).size entries := by
    simp only [N, prodBitEncoding_size]
  have hinitial := singleRightDynamicState_size P initial
  have hinitial' : S.size initial =
      2 * closedLabelledRawBackedBitEncoding.size initial.val.1 + 1 +
        closedLabelledRawBackedBitEncoding.size initial.val.2 := hinitial
  have hhostShape :
      ShapeCode.rawBackedBitEncoding.size
        initial.val.1.shape ≤ N := by
    have hraw := shapeRawBits_le_labelledRawBits initial.val.1
    rw [hinput, hinitial']
    omega
  have hgadget :
      closedLabelledRawBackedBitEncoding.size initial.val.2 ≤ N := by
    rw [hinput, hinitial']
    omega
  have hconsumed :
      (listBitEncoding unitBitEncoding).size consumed ≤
        (listBitEncoding unitBitEncoding).size entries := by
    rw [hsplit]
    simpa using listBitEncoding_size_take_le unitBitEncoding
      (consumed ++ remaining) consumed.length
  have hmarkers : consumed.length ≤ N := by
    have hlength := length_le_listBitEncodingSize
      unitBitEncoding consumed
    omega
  have hretained := dynamicStateAfter_gadget P initial consumed
  have hcurrent := dynamicStateAfter_hostRawBitSize_le
    P initial consumed
  have hx :
      ShapeCode.rawBackedBitEncoding.size initial.val.1.shape +
        closedLabelledRawBackedBitEncoding.size initial.val.2 +
        consumed.length + 1 ≤ N + 1 := by
    rw [hinput, hinitial']
    have hlength := length_le_listBitEncodingSize
      unitBitEncoding consumed
    have hraw := shapeRawBits_le_labelledRawBits initial.val.1
    omega
  have hcurrent' :
      closedLabelledRawBackedBitEncoding.size current.val.1 ≤
        H * q := by
    calc
      _ ≤ H * (ShapeCode.rawBackedBitEncoding.size
              initial.val.1.shape +
            closedLabelledRawBackedBitEncoding.size initial.val.2 +
            consumed.length + 1) ^ 18 := hcurrent
      _ ≤ H * q := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left hx 18
  have hq : N + 1 ≤ q := by
    dsimp [q]
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ N + 1 by omega) (show 1 ≤ 18 by omega)
  rw [hrun, monomialMajorant_eval]
  change S.size current ≤ (2 * H + 2) * q
  rw [singleRightDynamicState_size, hretained]
  calc
    2 * closedLabelledRawBackedBitEncoding.size current.val.1 +
        1 + closedLabelledRawBackedBitEncoding.size initial.val.2 ≤
      2 * (H * q) + 1 + N := by omega
    _ ≤ 2 * (H * q) + 2 * q := by omega
    _ = (2 * H + 2) * q := by ring

/-- A genuine costed TM2 fold over source-paid marker words. The
short signature is not encoded; each state carries its actual host and
gadget code, and the erased witness certifies palette legality. -/
noncomputable def singleRightDynamicFoldProgram :
    Structured.Program
      (SingleRightDynamicState P width × List Unit)
      (SingleRightDynamicState P width)
      (inputEncoding (singleRightDynamicStateBitEncoding P width)
        unitBitEncoding)
      (singleRightDynamicStateBitEncoding P width) :=
  Structured.threadedListFold
    (singleRightDynamicStateBitEncoding P width) unitBitEncoding
    (singleRightDynamicMarkedStepProgram P)
    (2 * singleRightDynamicHostSizeCoefficient P + 2) 18
    (singleRightDynamicStep_prefixBound P)

/-- The dynamic fold program iterates the insertion step over the markers. -/
@[simp] theorem singleRightDynamicFoldProgram_run
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    (singleRightDynamicFoldProgram P).run (initial, markers) =
      dynamicStateAfter P initial markers := by
  rw [singleRightDynamicFoldProgram,
    Structured.threadedListFold_run,
    foldWords_eq_stateAfter]
  rfl

end SymPlGH.Bridge
