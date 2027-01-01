module

public import SymPlGH.Paper.Witnesses.PinnedPrimarySplit
public import SymPlGH.Paper.Witnesses.PointFrameEval

/-!
# Pinned sorted sheets through the point frame

Pinned one-face evaluation of sorted sheets, for the one-face theorem of Section 48. After the pinned primary split
(`pinned_primary_split`) the remaining factor is the value of the two-power datum
on the induced palette of the pinned completed palette. An induced pin field is
a nonzero scalar times the point indicator of one two-power label, and an
induced moment field is the projected degree field of the unpinned palette. So
the induced input is the input of the pointed presentation of the two-power
datum (`twoPowerPresentation`, the retained block with the projected degree
fields) with the scalars of the pins factored out: each moment field keeps its
label, each pin becomes the point indicator of its label.

* `toPointedInput`, `inducedValue_eq_scalar_mul`: the relabelled input and the
  factorization of the value.
* `inducedToPointedFiniteQuery`: the structured query.
* `pinned_sorted_evaluation`: under the conclusions of Theorem 11.1 and the
  field hypotheses of the point frame, finite raw type of the point frame of
  the two-power datum gives polynomial-time evaluation of every pinned input
  of the phased block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "PP" => pinnedPresentation D
local notation "RR" => pinnedPalette D

abbrev NatBits_pinnedPrimaryPointed := natBitEncoding
abbrev RowBits_pinnedPrimaryPointed := listBitEncoding NatBits_pinnedPrimaryPointed
abbrev RowsBits_pinnedPrimaryPointed := listBitEncoding RowBits_pinnedPrimaryPointed
abbrev PlaneBits_pinnedPrimaryPointed := bitizedEncoding encodePlaneInput encodePlaneInput_injective
abbrev ValueBits_pinnedPrimaryPointed (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

section Pointed

variable {m n : ℕ} (L : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D)
    (pinnedPalette D))

/-- **The two-power datum** of the pinned primary split: the retained block and
the projected degree fields of the moments of both shores. -/
def twoPowerPresentation : SymPlGH.TwoSorted.Presentation n n where
  field := F
  block := L.projectedBlock
  leftFields := List.ofFn fun j : Fin D.period => L.projectedField false (leftMark D 0 j)
  rightFields := List.ofFn fun j : Fin D.period => L.projectedField true (rightMark D 0 j)

/-- The pointed presentation of the two-power datum: its fields and the point
indicators of all two-power labels. -/
abbrev pointedTwoPower : SymPlGH.TwoSorted.Presentation n n := pointedPresentation
    (twoPowerPresentation D L)

theorem twoPower_leftFields_length : (twoPowerPresentation D L).leftFields.length = D.period :=
  List.length_ofFn

theorem twoPower_rightFields_length : (twoPowerPresentation D L).rightFields.length = D.period :=
  List.length_ofFn

/-- The pinned completed field named by a left induced mark. -/
def leftSource (mark : Fin L.inducedPalette.leftFields.length) : Fin (PP).leftFields.length :=
  L.sourceLabel false mark

/-- The pinned completed field named by a right induced mark. -/
def rightSource (mark : Fin L.inducedPalette.rightFields.length) : Fin (PP).rightFields.length :=
  L.sourceLabel true mark

variable (leftPinLabel : Fin l → Fin n) (rightPinLabel : Fin r → Fin n)
  (leftScalar : Fin l → Fin D.period → F.K) (rightScalar : Fin r → Fin D.period → F.K)

/-- The label of the pointed presentation for a pinned completed field of the
left shore: the same moment field, or the point indicator of the label of the
pin. -/
def leftPointedLabel (k : Fin (PP).leftFields.length) : Fin
    (pointedTwoPower D L).leftFields.length :=
  Fin.cases (motive := fun _ => Fin (pointedTwoPower D L).leftFields.length)
    (oldLabel (Fin.cast (twoPower_leftFields_length D L).symm (leftCode D k).2))
    (fun x => pointLabel (twoPowerPresentation D L).leftFields (leftPinLabel x)) (leftCode D k).1

/-- The label of the pointed presentation for a pinned completed field of the
right shore. -/
def rightPointedLabel (k : Fin (PP).rightFields.length) : Fin
    (pointedTwoPower D L).rightFields.length :=
  Fin.cases (motive := fun _ => Fin (pointedTwoPower D L).rightFields.length)
    (oldLabel (Fin.cast (twoPower_rightFields_length D L).symm (rightCode D k).2))
    (fun y => pointLabel (twoPowerPresentation D L).rightFields (rightPinLabel y)) (rightCode D k).1

/-- The scalar of a pinned completed field of the left shore: `1` for a moment,
the scalar of the induced pin field for a pin. -/
def leftPointedScalar (k : Fin (PP).leftFields.length) : F.K :=
  Fin.cases (motive := fun _ => F.K) 1 (fun x => leftScalar x (leftCode D k).2) (leftCode D k).1

/-- The scalar of a pinned completed field of the right shore. -/
def rightPointedScalar (k : Fin (PP).rightFields.length) : F.K :=
  Fin.cases (motive := fun _ => F.K) 1 (fun y => rightScalar y (rightCode D k).2) (rightCode D k).1

/-- The induced input relabelled in the pointed presentation of the two-power
datum. -/
def toPointedInput (input : FieldedInput L.inducedPalette) : FieldedInput
    (pointedTwoPower D L) where
  graph := input.graph
  leftMarks v := (input.leftMarks v).map fun mark => leftPointedLabel D L leftPinLabel
      (leftSource D L mark)
  rightMarks v := (input.rightMarks v).map fun mark => rightPointedLabel D L rightPinLabel
      (rightSource D L mark)

/-- The product of the pin scalars of an induced input. -/
def pointedScalar (input : FieldedInput L.inducedPalette) : F.K :=
  (∏ v, ((input.leftMarks v).map fun mark =>
      leftPointedScalar D leftScalar (leftSource D L mark)).prod) *
    ∏ v, ((input.rightMarks v).map fun mark =>
      rightPointedScalar D rightScalar (rightSource D L mark)).prod

variable (leftPin : ∀ x j y, L.projectedField false (leftMark D x.succ j) y =
    if y = leftPinLabel x then leftScalar x j else 0)
  (rightPin : ∀ x j y, L.projectedField true (rightMark D x.succ j) y =
    if y = rightPinLabel x then rightScalar x j else 0)

/-- A left table of the pointed presentation, in the coefficient field. -/
def pointedLeftTable (k : Fin (pointedTwoPower D L).leftFields.length) (y : Fin n) : F.K :=
  (pointedTwoPower D L).leftFields.get k y

/-- A right table of the pointed presentation, in the coefficient field. -/
def pointedRightTable (k : Fin (pointedTwoPower D L).rightFields.length) (y : Fin n) : F.K :=
  (pointedTwoPower D L).rightFields.get k y

theorem pointedLeftTable_old (j : Fin D.period) (y : Fin n) :
    pointedLeftTable D L (oldLabel (Fin.cast (twoPower_leftFields_length D L).symm j)) y =
      L.projectedField false (leftMark D 0 j) y :=
  (congrFun (pointedFields_get_oldLabel _) y).trans (congrFun (List.get_ofFn _ _) y)

theorem pointedRightTable_old (j : Fin D.period) (y : Fin n) :
    pointedRightTable D L (oldLabel (Fin.cast (twoPower_rightFields_length D L).symm j)) y =
      L.projectedField true (rightMark D 0 j) y :=
  (congrFun (pointedFields_get_oldLabel _) y).trans (congrFun (List.get_ofFn _ _) y)

theorem pointedLeftTable_point (c y : Fin n) :
    pointedLeftTable D L (pointLabel (twoPowerPresentation D L).leftFields c) y = if y =
        c then 1 else 0 :=
  congrFun (pointedFields_get_pointLabel _ c) y

theorem pointedRightTable_point (c y : Fin n) :
    pointedRightTable D L (pointLabel (twoPowerPresentation D L).rightFields c) y = if y =
        c then 1 else 0 :=
  congrFun (pointedFields_get_pointLabel _ c) y

include leftPin in
theorem induced_left_get (mark : Fin L.inducedPalette.leftFields.length) (y : Fin n) :
    L.inducedPalette.leftFields.get mark y =
      leftPointedScalar D leftScalar (leftSource D L mark) *
        pointedLeftTable D L (leftPointedLabel D L leftPinLabel (leftSource D L mark)) y := by
  have read : L.inducedPalette.leftFields.get mark y = L.projectedField false
      (leftSource D L mark) y :=
    L.inducedMark_read false mark y
  rw [read]
  generalize leftSource D L mark = k
  rw [← leftMark_leftCode D k]
  unfold leftPointedScalar leftPointedLabel
  rw [leftCode_leftMark]
  obtain ⟨c, j⟩ := leftCode D k
  cases c using Fin.cases with
  | zero =>
    change _ = 1 * pointedLeftTable D L (oldLabel
        (Fin.cast (twoPower_leftFields_length D L).symm j)) y
    rw [one_mul, pointedLeftTable_old]
  | succ x =>
    change _ = leftScalar x j * pointedLeftTable D L
      (pointLabel (twoPowerPresentation D L).leftFields (leftPinLabel x)) y
    rw [pointedLeftTable_point]
    refine (leftPin x j y).trans ?_
    have e : (if y = leftPinLabel x then leftScalar x j else (0 : F.K)) =
        leftScalar x j * (if y = leftPinLabel x then 1 else 0) := by
      split_ifs <;> simp
    exact e

include rightPin in
theorem induced_right_get (mark : Fin L.inducedPalette.rightFields.length) (y : Fin n) :
    L.inducedPalette.rightFields.get mark y =
      rightPointedScalar D rightScalar (rightSource D L mark) *
        pointedRightTable D L (rightPointedLabel D L rightPinLabel (rightSource D L mark)) y := by
  have read : L.inducedPalette.rightFields.get mark y = L.projectedField true
      (rightSource D L mark) y :=
    L.inducedMark_read true mark y
  rw [read]
  generalize rightSource D L mark = k
  rw [← rightMark_rightCode D k]
  unfold rightPointedScalar rightPointedLabel
  rw [rightCode_rightMark]
  obtain ⟨c, j⟩ := rightCode D k
  cases c using Fin.cases with
  | zero =>
    change _ = 1 * pointedRightTable D L (oldLabel
        (Fin.cast (twoPower_rightFields_length D L).symm j)) y
    rw [one_mul, pointedRightTable_old]
  | succ x =>
    change _ = rightScalar x j * pointedRightTable D L
      (pointLabel (twoPowerPresentation D L).rightFields (rightPinLabel x)) y
    rw [pointedRightTable_point]
    refine (rightPin x j y).trans ?_
    have e : (if y = rightPinLabel x then rightScalar x j else (0 : F.K)) =
        rightScalar x j * (if y = rightPinLabel x then 1 else 0) := by
      split_ifs <;> simp
    exact e

/-- The value of the pointed presentation on an input, in the coefficient field. -/
def pointedValue (input : FieldedInput (pointedTwoPower D L)) : F.K :=
  fieldedValue (pointedTwoPower D L) input

include leftPin rightPin in
/-- The value of an induced input is the product of its pin scalars times the
value of its relabelled input in the pointed presentation. -/
theorem inducedValue_eq_scalar_mul (input : FieldedInput L.inducedPalette) :
    fieldedValue L.inducedPalette input =
      pointedScalar D L leftScalar rightScalar input *
        pointedValue D L (toPointedInput D L leftPinLabel rightPinLabel input) := by
  unfold pointedValue
  rw [fieldedValue_eq_weightedBaseValue, fieldedValue_eq_weightedBaseValue]
  have hl : (fun v y => ((input.leftMarks v).map fun label => L.inducedPalette.leftFields.get label
      y).prod) =
      fun v y => ((input.leftMarks v).map fun mark =>
          leftPointedScalar D leftScalar (leftSource D L mark)).prod *
        (((toPointedInput D L leftPinLabel rightPinLabel input).leftMarks v).map
          fun label => pointedLeftTable D L label y).prod := by
    funext v y
    change _ = _ * (((input.leftMarks v).map fun mark => leftPointedLabel D L leftPinLabel
        (leftSource D L mark)).map
      fun label => pointedLeftTable D L label y).prod
    rw [List.map_map]
    simp only [Function.comp_def, induced_left_get D L leftPinLabel leftScalar leftPin]
    exact List.prod_map_mul
  have hr : (fun v y => ((input.rightMarks v).map fun label => L.inducedPalette.rightFields.get
      label y).prod) =
      fun v y => ((input.rightMarks v).map fun mark =>
          rightPointedScalar D rightScalar (rightSource D L mark)).prod *
        (((toPointedInput D L leftPinLabel rightPinLabel input).rightMarks v).map
          fun label => pointedRightTable D L label y).prod := by
    funext v y
    change _ = _ * (((input.rightMarks v).map fun mark =>
        rightPointedLabel D L rightPinLabel (rightSource D L mark)).map
      fun label => pointedRightTable D L label y).prod
    rw [List.map_map]
    simp only [Function.comp_def, induced_right_get D L rightPinLabel rightScalar rightPin]
    exact List.prod_map_mul
  rw [hl, hr]
  exact (weightedBaseValue_smul _ _ _ _ _ _ _).trans rfl

/-! ### The program -/

/-- The table of the numbers of the pointed labels of the left fields. -/
def leftLabelTable : List ℕ :=
  List.ofFn fun k : Fin (PP).leftFields.length => (leftPointedLabel D L leftPinLabel k).val

/-- The table of the numbers of the pointed labels of the right fields. -/
def rightLabelTable : List ℕ :=
  List.ofFn fun k : Fin (PP).rightFields.length => (rightPointedLabel D L rightPinLabel k).val

/-- Relabel every mark of every row through a fixed table. -/
def relabelRowsProgram (table : List ℕ) : Program MarkRows MarkRows RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed := by
  let entry := (selectFramedListGetD NatBits_pinnedPrimaryPointed 0).comp
    ((Program.identity NatBits_pinnedPrimaryPointed).fanout (constant NatBits_pinnedPrimaryPointed (listBitEncoding NatBits_pinnedPrimaryPointed) table))
  exact mapFramedList (mapFramedList entry)

theorem relabelRowsProgram_run (table : List ℕ) (rows : MarkRows) :
    (relabelRowsProgram table).run rows = rows.map (List.map fun k => table[k]?.getD 0) := by
  simp only [relabelRowsProgram]
  erw [mapFramedList_run]
  refine List.map_congr_left fun row _ => ?_
  erw [mapFramedList_run]
  refine List.map_congr_left fun k _ => ?_
  simp

/-- The numeric record of the relabelled input. -/
def toPointedRecordProgram :
    Program (FieldedInput L.inducedPalette) (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits L.inducedPalette) canonicalRecordBits :=
  let src := fieldedCanonicalRecordProgram L.inducedPalette
  let rows := (projectSecond PlaneBits_pinnedPrimaryPointed (prodBitEncoding RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed)).comp src
  ((projectFirst PlaneBits_pinnedPrimaryPointed (prodBitEncoding RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed)).comp src).fanout
    (((relabelRowsProgram (leftLabelTable D L leftPinLabel)).comp
        ((projectFirst RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed).comp rows)).fanout
      ((relabelRowsProgram (rightLabelTable D L rightPinLabel)).comp
        ((projectSecond RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed).comp rows)))

theorem leftLabelTable_get (mark : Fin L.inducedPalette.leftFields.length) :
    (leftLabelTable D L leftPinLabel)[mark.val]?.getD 0 =
      (leftPointedLabel D L leftPinLabel (leftSource D L mark)).val := by
  have hk : mark.val < (PP).leftFields.length := lt_of_lt_of_eq mark.isLt List.length_ofFn
  simp only [leftLabelTable, List.getElem?_ofFn, hk, dite_true, Option.getD_some]
  rfl

theorem rightLabelTable_get (mark : Fin L.inducedPalette.rightFields.length) :
    (rightLabelTable D L rightPinLabel)[mark.val]?.getD 0 =
      (rightPointedLabel D L rightPinLabel (rightSource D L mark)).val := by
  have hk : mark.val < (PP).rightFields.length := lt_of_lt_of_eq mark.isLt List.length_ofFn
  simp only [rightLabelTable, List.getElem?_ofFn, hk, dite_true, Option.getD_some]
  rfl

theorem toPointedRecordProgram_run (input : FieldedInput L.inducedPalette) :
    (toPointedRecordProgram D L leftPinLabel rightPinLabel).run input =
      (toPointedInput D L leftPinLabel rightPinLabel input).publicRecord := by
  simp only [toPointedRecordProgram, Program.comp_run, Program.fanout_run,
      fieldedCanonicalRecordProgram_run,
    projectFirst_run, projectSecond_run, relabelRowsProgram_run]
  unfold FieldedInput.publicRecord toPointedInput
  simp only [List.map_ofFn, Function.comp_def, List.map_map, leftLabelTable_get,
      rightLabelTable_get]

/-- The compiler from induced inputs to inputs of the pointed presentation. -/
def toPointedProgram :
    Program (ResidueInput L.inducedGrading) (FieldedInput (pointedTwoPower D L))
        (residueInputBits L.inducedGrading)
      (fieldedInputBits (pointedTwoPower D L)) := by
  let record := (toPointedRecordProgram D L leftPinLabel rightPinLabel).restrictInput
    (predicate := L.inducedGrading.Law)
  let certified := record.certifyOutput (predicate := FieldedRecordValid (pointedTwoPower D L)) (by
    intro input
    change FieldedRecordValid _ ((toPointedRecordProgram D L leftPinLabel rightPinLabel).run
        input.val)
    rw [toPointedRecordProgram_run]
    exact (toPointedInput D L leftPinLabel rightPinLabel input.val).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram (pointedTwoPower D L)).comp certified

theorem toPointedProgram_run (input : ResidueInput L.inducedGrading) :
    (toPointedProgram D L leftPinLabel rightPinLabel).run input =
      toPointedInput D L leftPinLabel rightPinLabel input.val := by
  apply FieldedInput.publicRecord_injective (pointedTwoPower D L)
  change (CertifiedFieldedRecord.toFieldedInput _).publicRecord = _
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
  exact toPointedRecordProgram_run D L leftPinLabel rightPinLabel input.val

/-! ### The scalar program -/

/-- The table of the scalars of the left fields. -/
def leftScalarTable : List F.K :=
  List.ofFn fun k : Fin (PP).leftFields.length => leftPointedScalar D leftScalar k

/-- The table of the scalars of the right fields. -/
def rightScalarTable : List F.K :=
  List.ofFn fun k : Fin (PP).rightFields.length => rightPointedScalar D rightScalar k

/-- The product over all rows and marks of the scalars of the marks. -/
def rowsMarkScalarProgram (table : List F.K) : Program MarkRows F.K RowsBits_pinnedPrimaryPointed (ValueBits_pinnedPrimaryPointed F) := by
  let entry := (selectFramedListGetD (ValueBits_pinnedPrimaryPointed F) 1).comp
    ((Program.identity NatBits_pinnedPrimaryPointed).fanout (constant NatBits_pinnedPrimaryPointed (listBitEncoding (ValueBits_pinnedPrimaryPointed F)) table))
  let rowProduct := (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
      (mapFramedList entry)
  exact (bitizedFieldListProductProgram F.toValueCodecPresentation).comp (mapFramedList rowProduct)

theorem rowsMarkScalarProgram_run (table : List F.K) (rows : MarkRows) :
    (rowsMarkScalarProgram table).run rows =
      (rows.map fun row => (row.map fun k => table[k]?.getD 1).prod).prod := by
  simp only [rowsMarkScalarProgram, Program.comp_run, bitizedFieldListProductProgram_run]
  erw [mapFramedList_run]
  refine congrArg List.prod (List.map_congr_left fun row _ => ?_)
  simp only [Program.comp_run, bitizedFieldListProductProgram_run]
  erw [mapFramedList_run]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  simp only [selectFramedListGetD_run, Program.comp_run, Program.fanout_run, Program.identity_run]
  rfl

/-- The pin scalar of an induced input, from its mark rows. -/
def pointedScalarProgram :
    Program (ResidueInput L.inducedGrading) F.K (residueInputBits L.inducedGrading)
        (ValueBits_pinnedPrimaryPointed F) := by
  let record := (fieldedCanonicalRecordProgram L.inducedPalette).restrictInput
      (predicate := L.inducedGrading.Law)
  let rows := (projectSecond PlaneBits_pinnedPrimaryPointed (prodBitEncoding RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed)).comp record
  let left := (rowsMarkScalarProgram (leftScalarTable D leftScalar)).comp
      ((projectFirst RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed).comp rows)
  let right := (rowsMarkScalarProgram (rightScalarTable D rightScalar)).comp
    ((projectSecond RowsBits_pinnedPrimaryPointed RowsBits_pinnedPrimaryPointed).comp rows)
  exact (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp (left.fanout right)

theorem pointedScalarProgram_run (input : ResidueInput L.inducedGrading) :
    (pointedScalarProgram D L leftScalar rightScalar).run input =
      pointedScalar D L leftScalar rightScalar input.val := by
  change (rowsMarkScalarProgram (leftScalarTable D leftScalar)).run
      ((fieldedCanonicalRecordProgram L.inducedPalette).run input.val).2.1 *
    (rowsMarkScalarProgram (rightScalarTable D rightScalar)).run
      ((fieldedCanonicalRecordProgram L.inducedPalette).run input.val).2.2 = _
  rw [fieldedCanonicalRecordProgram_run, rowsMarkScalarProgram_run, rowsMarkScalarProgram_run]
  unfold FieldedInput.publicRecord pointedScalar
  have hl (mark : Fin L.inducedPalette.leftFields.length) :
      (leftScalarTable D leftScalar)[mark.val]?.getD 1 = leftPointedScalar D leftScalar
          (leftSource D L mark) := by
    have hk : mark.val < (PP).leftFields.length := lt_of_lt_of_eq mark.isLt List.length_ofFn
    simp only [leftScalarTable, List.getElem?_ofFn, hk, dite_true, Option.getD_some]
    rfl
  have hr (mark : Fin L.inducedPalette.rightFields.length) :
      (rightScalarTable D rightScalar)[mark.val]?.getD 1 =
        rightPointedScalar D rightScalar (rightSource D L mark) := by
    have hk : mark.val < (PP).rightFields.length := lt_of_lt_of_eq mark.isLt List.length_ofFn
    simp only [rightScalarTable, List.getElem?_ofFn, hk, dite_true, Option.getD_some]
    rfl
  simp only [List.map_ofFn, Function.comp_def, List.map_map, hl, hr]
  exact congrArg₂ (fun a b : F.K => a * b) List.prod_ofFn List.prod_ofFn

/-- **The query from the induced palette to the pointed presentation**: one
query, the relabelled input; the answer is multiplied by the pin scalars. -/
def inducedToPointedFiniteQuery
    (leftPin : ∀ x j y, L.projectedField false (leftMark D x.succ j) y =
      if y = leftPinLabel x then leftScalar x j else 0)
    (rightPin : ∀ x j y, L.projectedField true (rightMark D x.succ j) y =
      if y = rightPinLabel x then rightScalar x j else 0) :
    StructuredFiniteQuery (residueInputBits L.inducedGrading)
        (fieldedInputBits (pointedTwoPower D L))
      (ValueBits_pinnedPrimaryPointed F) (ValueBits_pinnedPrimaryPointed F)
      (residueValue L.inducedGrading) (fieldedValue (pointedTwoPower D L)) := by
  let I := residueInputBits L.inducedGrading
  let V := ValueBits_pinnedPrimaryPointed F
  let factor := (pointedScalarProgram D L leftScalar rightScalar).comp (projectFirst I V)
  let reduction : ProgramRecovery I (fieldedInputBits (pointedTwoPower D L)) V V
      (residueValue L.inducedGrading) (fieldedValue (pointedTwoPower D L)) :=
    { transformProgram := toPointedProgram D L leftPinLabel rightPinLabel
      recoverProgram := (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
        (factor.fanout (projectSecond I V))
      correct := by
        intro input
        change (pointedScalarProgram D L leftScalar rightScalar).run input *
          pointedValue D L ((toPointedProgram D L leftPinLabel rightPinLabel).run input) = _
        rw [pointedScalarProgram_run, toPointedProgram_run]
        exact (inducedValue_eq_scalar_mul D L leftPinLabel rightPinLabel leftScalar rightScalar
          leftPin rightPin input.val).symm }
  exact reduction.toStructuredFiniteQuery 0

end Pointed

section Evaluation

variable {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]

/-- **Pinned evaluation of a sorted sheet** (Section 48;
Section 11 with terminals). Under the conclusions of Theorem 11.1 at
the dephased split `K = χ ⊗ C`, with a conjugation and the square roots
`√k`, `k ≤ n²`, in the coefficient field, there is a lift whose two-power datum
(the retained block `C` with the projected degree fields) has a point frame
such that: if the point frame has finite raw type, then the pinned value of the
phased block is computed in polynomial time, for pins at arbitrary vertices,
at most one per vertex. -/
theorem pinned_sorted_evaluation
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    (conjugation : ∃ conj : F.K →+* F.K, ∀ z, F.complexEmbedding (conj z) = star
        (F.complexEmbedding z))
    (squareRoots : ∀ k ≤ n ^ 2, ∃ root : F.K,
      F.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale k) :
    ∃ (L : TwoPrimaryMarkLift (m := m) (n := n) PP RR) (s h : ℕ) (hpos : 0 < h)
      (leftRoots : ∀ mark : Fin (twoPowerPresentation D L).leftFields.length, ∀ x,
        (twoPowerPresentation D L).leftFields.get mark x = 0 ∨
          (twoPowerPresentation D L).leftFields.get mark x ^ h = 1)
      (rightRoots : ∀ mark : Fin (twoPowerPresentation D L).rightFields.length, ∀ y,
        (twoPowerPresentation D L).rightFields.get mark y = 0 ∨
          (twoPowerPresentation D L).rightFields.get mark y ^ h = 1),
      L.projectedBlock = C ∧
      (PointFrameFRT (twoPowerPresentation D L) h hpos leftRoots rightRoots s →
        PlanarHom.Complexity.FP (PlanarHom.Complexity.BitEncoding.ofLocal (pinnedInputBits D))
          (PlanarHom.Complexity.BitEncoding.ofLocal (ValueBits_pinnedPrimaryPointed F)) (pinnedPhysicalValue D)) := by
  obtain ⟨L, core, fullRoots, leftPinField, rightPinField, ⟨query⟩⟩ :=
    pinned_primary_split D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
        innerRoots hadC
      oddRows oddColumns odd read parentPeriod roots laws finite
  have hn : 0 < n := Fin.pos (row ⟨0, positive⟩).2
  have leftRoots : ∀ mark : Fin (twoPowerPresentation D L).leftFields.length, ∀ x,
      (twoPowerPresentation D L).leftFields.get mark x = 0 ∨
        (twoPowerPresentation D L).leftFields.get mark x ^ L.period.twoPeriod = 1 := by
    intro mark x
    rw [show (twoPowerPresentation D L).leftFields.get mark = _ from List.get_ofFn _ _]
    exact L.projectedField_rootOrZero fullRoots false _ x
  have rightRoots : ∀ mark : Fin (twoPowerPresentation D L).rightFields.length, ∀ y,
      (twoPowerPresentation D L).rightFields.get mark y = 0 ∨
        (twoPowerPresentation D L).rightFields.get mark y ^ L.period.twoPeriod = 1 := by
    intro mark y
    rw [show (twoPowerPresentation D L).rightFields.get mark = _ from List.get_ofFn _ _]
    exact L.projectedField_rootOrZero fullRoots true _ y
  refine ⟨L, L.entryExponent, L.period.twoPeriod, L.period.twoPeriod_pos, leftRoots, rightRoots,
      core,
    fun frt => ?_⟩
  have hadamard : (show Matrix (Fin n) (Fin n) ℂ from
      fun i j => (twoPowerPresentation D L).field.complexEmbedding
        ((twoPowerPresentation D L).block i j)).IsHadamard := by
    have e : (show Matrix (Fin n) (Fin n) ℂ from
        fun i j => (twoPowerPresentation D L).field.complexEmbedding
            ((twoPowerPresentation D L).block i j)) =
        C.map F.complexEmbedding := by
      funext i j
      change F.complexEmbedding (L.projectedBlock i j) = F.complexEmbedding (C i j)
      rw [core]
    rw [e]
    exact hadC
  exact fp_of_query_to_pointed (twoPowerPresentation D L) L.entryExponent hn
    (fun i j => L.projectedBlock_entryRoot i j) hadamard L.period.twoPeriod L.period.twoPeriod_pos
    leftRoots rightRoots conjugation squareRoots frt
    ((inducedToPointedFiniteQuery D L (fun x => (row (D.leftClass x)).2)
        (fun x => (column (D.rightClass x)).2)
      (fun x j => (D.leftPhase x ^ j.val) ^ L.period.power)
          (fun x j => (D.rightPhase x ^ j.val) ^ L.period.power)
      leftPinField rightPinField).comp query)

end Evaluation

end SymPlGH.Paper.Witnesses
