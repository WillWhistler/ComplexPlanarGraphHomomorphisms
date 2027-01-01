module

public import SymPlGH.Problem.ProductPendantTemplate
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedSingletonMacroAdapter

/-!
# Printing a closed product query as individual marks

The source is the finite one-table product language. Its literal
labels select fixed rooted templates. Every row in the query
carries exactly one mark in the original residue palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ProductPendant

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- Both template menus use the same number of private clones. -/
structure QueryMenus (R : ResiduePalette P) (H : ProductRootResources P) where
  width : ℕ
  left : ProductWordMenu P.leftFields.get R.left_grade
    (productOneTablePresentation P R H).leftFields.get
    (productOneTableResiduePalette P R H).left_grade R.leftOrder width
  right : ProductWordMenu P.rightFields.get R.right_grade
    (productOneTablePresentation P R H).rightFields.get
    (productOneTableResiduePalette P R H).right_grade R.rightOrder width

namespace QueryMenus

variable {H : ProductRootResources P} (Z : Resources P R) (M : QueryMenus R H)

local notation "ProductPalette" => productOneTableResiduePalette P R H
local notation "ProductPresentation" => productOneTablePresentation P R H

/-- The marked rooted template of a left product label, formed from its head and tail words. -/
def leftTemplate (label : Fin (ProductPresentation).leftFields.length) :
    MarkedRootedMacro R false M.width (M.width*2) :=
  Z.wordTemplate false (M.left.head label) (M.left.tail label)

/-- The marked rooted template of a right product label, formed from its head and tail words. -/
def rightTemplate (label : Fin (ProductPresentation).rightFields.length) :
    MarkedRootedMacro R true M.width (M.width*2) :=
  Z.wordTemplate true (M.right.head label) (M.right.tail label)

set_option backward.isDefEq.respectTransparency false in
/-- The labelled macro plane input of a single-residue input satisfies the marked residue law. -/
theorem legal (input : SingleResidueInput ProductPalette) :
    input.toLabelledMacroPlaneInput.MarkedResidueLaw (M.leftTemplate Z) (M.rightTemplate Z) := by
  constructor
  · intro v
    change (M.leftTemplate Z (input.toLabelledMacroPlaneInput.leftLabel v)).LegalAt
      (input.val.graph.val.leftDegree v)
    rw [show input.toLabelledMacroPlaneInput.leftLabel v = input.literalLeftLabel v
      from input.toLabelledMacroPlaneInput_leftLabel v]
    apply Z.wordTemplate_legalAt
    change (R.left_grade (M.left.head (input.literalLeftLabel v)) +
      ∑ i, R.left_grade (M.left.tail (input.literalLeftLabel v) i)) % R.leftOrder =
        input.val.graph.val.leftDegree v % R.leftOrder
    rw [M.left.sumGrade (input.literalLeftLabel v)]
    obtain ⟨mark,row,grade⟩ := input.property.1 v
    have lab : input.literalLeftLabel v = mark := by
      have eq := (input.leftMarks_eq_literalSingleton v).symm.trans row
      exact List.cons.inj eq |>.1
    rw [lab]
    exact grade
  · intro v
    change (M.rightTemplate Z (input.toLabelledMacroPlaneInput.rightLabel v)).LegalAt
      (input.val.graph.val.rightDegree v)
    rw [show input.toLabelledMacroPlaneInput.rightLabel v = input.literalRightLabel v
      from input.toLabelledMacroPlaneInput_rightLabel v]
    apply Z.wordTemplate_legalAt
    change (R.right_grade (M.right.head (input.literalRightLabel v)) +
      ∑ i, R.right_grade (M.right.tail (input.literalRightLabel v) i)) % R.rightOrder =
        input.val.graph.val.rightDegree v % R.rightOrder
    rw [M.right.sumGrade (input.literalRightLabel v)]
    obtain ⟨mark,row,grade⟩ := input.property.2 v
    have lab : input.literalRightLabel v = mark := by
      have eq := (input.rightMarks_eq_literalSingleton v).symm.trans row
      exact List.cons.inj eq |>.1
    rw [lab]
    exact grade

/-- The marked macro assembly printing a closed product query with one template per mark. -/
def assembly (input : SingleResidueInput ProductPalette) :
    MarkedMacroAssembly R input.val.graph M.width (M.width*2) :=
  input.toLabelledMacroPlaneInput.markedAssembly _ _ (M.legal Z input)

/-- The assembly puts at each left vertex the left template of its literal label. -/
@[simp] theorem assembly_left (input : SingleResidueInput ProductPalette)
    (v : Fin input.val.graph.val.leftVertices) :
    (M.assembly Z input).left v = M.leftTemplate Z (input.literalLeftLabel v) :=
  congrArg (M.leftTemplate Z) (input.toLabelledMacroPlaneInput_leftLabel v)

/-- The assembly puts at each right vertex the right template of its literal label. -/
@[simp] theorem assembly_right (input : SingleResidueInput ProductPalette)
    (v : Fin input.val.graph.val.rightVertices) :
    (M.assembly Z input).right v = M.rightTemplate Z (input.literalRightLabel v) :=
  congrArg (M.rightTemplate Z) (input.toLabelledMacroPlaneInput_rightLabel v)

set_option backward.isDefEq.respectTransparency false in
private theorem assembly_row_lengths (input : SingleResidueInput ProductPalette) :
    (∀ v, ((M.assembly Z input).input.leftMarks v).length = 1) ∧
      ∀ v, ((M.assembly Z input).input.rightMarks v).length = 1 := by
  let C := M.assembly Z input
  let eqv := input.val.graph.val.macroVertexEquiv M.width (M.width*2)
  have left (place : VariableMacroWeights.Vertex input.val.graph.val M.width (M.width*2))
      (side : VariableMacroWeights.side place = false) : (C.placeLeft place).length = 1 := by
    rcases place with (a | a) | ⟨(a | a),(b | b)⟩
    all_goals simp [VariableMacroWeights.side, VariableMacroWeights.privateSide, shoreSide] at side
    all_goals simp [MarkedMacroAssembly.placeLeft, C, leftTemplate, rightTemplate, Resources.wordTemplate]
  have right (place : VariableMacroWeights.Vertex input.val.graph.val M.width (M.width*2))
      (side : VariableMacroWeights.side place = true) : (C.placeRight place).length = 1 := by
    rcases place with (a | a) | ⟨(a | a),(b | b)⟩
    all_goals simp [VariableMacroWeights.side, VariableMacroWeights.privateSide, shoreSide] at side
    all_goals simp [MarkedMacroAssembly.placeRight, C, leftTemplate, rightTemplate, Resources.wordTemplate]
  constructor
  · intro v
    apply left
    exact (VariableMacroWeights.side_numbered (eqv.symm (.inl v))).symm.trans
      (congrArg shoreSide (eqv.apply_symm_apply (.inl v)))
  · intro v
    apply right
    exact (VariableMacroWeights.side_numbered (eqv.symm (.inr v))).symm.trans
      (congrArg shoreSide (eqv.apply_symm_apply (.inr v)))

/-- The assembled product query satisfies the single-mark law. -/
theorem assembly_singleLaw (input : SingleResidueInput ProductPalette) :
    R.SingleLaw (M.assembly Z input).input := by
  obtain ⟨left,right⟩ := M.assembly_row_lengths Z input
  let C := M.assembly Z input
  constructor
  · intro v
    obtain ⟨mark,eq⟩ := List.length_eq_one_iff.mp (left v)
    have legal := C.input_legal.1 v
    change C.input.leftMarks v = [mark] at eq
    rw [eq] at legal
    exact ⟨mark,eq,by simpa only [List.map_singleton, List.sum_singleton,
      Nat.mod_eq_of_lt (R.leftGrade_lt mark)] using legal⟩
  · intro v
    obtain ⟨mark,eq⟩ := List.length_eq_one_iff.mp (right v)
    have legal := C.input_legal.2 v
    change C.input.rightMarks v = [mark] at eq
    rw [eq] at legal
    exact ⟨mark,eq,by simpa only [List.map_singleton, List.sum_singleton,
      Nat.mod_eq_of_lt (R.rightGrade_lt mark)] using legal⟩

set_option backward.isDefEq.respectTransparency false in
/-- The exact one-query input is produced by the shared marked writer. -/
def queryProgram : Program (SingleResidueInput ProductPalette) (SingleResidueInput R)
    (singleResidueBits ProductPalette) (singleResidueBits R) := by
  let source := (singletonMacroAdapterProgram ProductPalette).certifyOutput
    (predicate := fun row => row.MarkedResidueLaw (M.leftTemplate Z) (M.rightTemplate Z))
    (fun input => by simpa only [singletonMacroAdapterProgram_run] using M.legal Z input)
  let query := (LabelledMacroPlaneInput.markedQueryProgram
    (M.leftTemplate Z) (M.rightTemplate Z)).comp source
  exact ((Program.eraseSubtype (fieldedInputBits P) R.Law).comp query).certifyOutput
    (predicate := R.SingleLaw) (M.assembly_singleLaw Z)

/-- The query program returns the input of the assembly. -/
@[simp] theorem queryProgram_input (input : SingleResidueInput ProductPalette) :
    ((M.queryProgram Z).run input).val = (M.assembly Z input).input := rfl

end QueryMenus
end SymPlGH.TwoSorted.ProductPendant
