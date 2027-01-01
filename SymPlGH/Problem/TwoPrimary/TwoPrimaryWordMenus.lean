module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryClosedAssembly
public import SymPlGH.Problem.TwoSorted.TwoSortedSingletonMacroAdapter

/-!
# Fixed representative words for two-primary product tables

A product label retains its grade. Choose a witness word once per
label, pad the two finite menus to a common width, and use each
witness through the original source label positions.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped Classical BigOperators

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The product root resources of the induced palette, with the two-primary period on both shores. -/
def inducedProductRoots (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod) :
    ProductRootResources D.inducedPalette where
  leftOrder := D.period.twoPeriod
  leftPositive := D.period.twoPeriod_pos
  leftRootOrZero mark x := by
    have equal := D.inducedMark_read false mark x
    change D.inducedPalette.leftFields.get mark x = _ at equal
    rw [equal]
    exact D.projectedField_rootOrZero roots false (D.sourceLabel false mark) x
  rightOrder := D.period.twoPeriod
  rightPositive := D.period.twoPeriod_pos
  rightRootOrZero mark x := by
    have equal := D.inducedMark_read true mark x
    change D.inducedPalette.rightFields.get mark x = _ at equal
    rw [equal]
    exact D.projectedField_rootOrZero roots true (D.sourceLabel true mark) x

/-- The one-table product presentation of the induced palette. -/
abbrev productPresentation (H : ProductRootResources D.inducedPalette) : Presentation n n :=
  productOneTablePresentation D.inducedPalette D.inducedGrading H

/-- The residue palette of the product presentation. -/
abbrev productGrading (H : ProductRootResources D.inducedPalette) :
    ResiduePalette (D.productPresentation H) :=
  productOneTableResiduePalette D.inducedPalette D.inducedGrading H

/-- Fixed representatives for the two official product menus. -/
structure WordMenus (H : ProductRootResources D.inducedPalette) where
  width : ℕ
  leftWord : Fin (D.productPresentation H).leftFields.length → List (Fin D.inducedPalette.leftFields.length)
  rightWord : Fin (D.productPresentation H).rightFields.length → List (Fin D.inducedPalette.rightFields.length)
  leftBound : ∀ label, (leftWord label).length ≤ width
  rightBound : ∀ label, (rightWord label).length ≤ width
  left_grade : ∀ label, ((leftWord label).map D.inducedGrading.left_grade).sum % D.inducedGrading.leftOrder =
    (D.productGrading H).left_grade label
  right_grade : ∀ label, ((rightWord label).map D.inducedGrading.right_grade).sum % D.inducedGrading.rightOrder =
    (D.productGrading H).right_grade label
  leftValue : ∀ label, gradedProductTable D.inducedPalette.leftFields (leftWord label) =
    (D.productPresentation H).leftFields.get label
  rightValue : ∀ label, gradedProductTable D.inducedPalette.rightFields (rightWord label) =
    (D.productPresentation H).rightFields.get label

namespace WordMenus

variable {D} {H : ProductRootResources D.inducedPalette} (M : D.WordMenus H)

set_option backward.isDefEq.respectTransparency false in
/-- Read the fixed word for each single-table label on the original
plane graph. -/
def expand (input : SingleResidueInput (D.productGrading H)) :
    ResidueInput D.inducedGrading := by
  let output : FieldedInput D.inducedPalette := {
    graph := input.val.graph
    leftMarks := fun v => M.leftWord (input.literalLeftLabel v)
    rightMarks := fun v => M.rightWord (input.literalRightLabel v) }
  refine ⟨output,?_⟩
  obtain ⟨left,right⟩ := ResiduePalette.SingleLaw.to_law (D.productGrading H) input.val input.property
  constructor
  · intro v
    have grade := left v
    rw [input.leftMarks_eq_literalSingleton v] at grade
    simp only [List.map_singleton,List.sum_singleton,
      Nat.mod_eq_of_lt ((D.productGrading H).leftGrade_lt _)] at grade
    exact (M.left_grade _).trans grade
  · intro v
    have grade := right v
    rw [input.rightMarks_eq_literalSingleton v] at grade
    simp only [List.map_singleton,List.sum_singleton,
      Nat.mod_eq_of_lt ((D.productGrading H).rightGrade_lt _)] at grade
    exact (M.right_grade _).trans grade

set_option backward.isDefEq.respectTransparency false in
/-- The packed template of a left product label, from its representative word. -/
def leftTemplate (label : Fin (D.productPresentation H).leftFields.length) :
    MarkedRootedMacro R false M.width (M.width*2) :=
  D.packedWord false ((M.leftWord label).map (D.sourceLabel false))
    (by simpa only [List.length_map] using M.leftBound label)

set_option backward.isDefEq.respectTransparency false in
/-- The packed template of a right product label, from its representative word. -/
def rightTemplate (label : Fin (D.productPresentation H).rightFields.length) :
    MarkedRootedMacro R true M.width (M.width*2) :=
  D.packedWord true ((M.rightWord label).map (D.sourceLabel true))
    (by simpa only [List.length_map] using M.rightBound label)

set_option backward.isDefEq.respectTransparency false in
/-- The marked macro assembly of a product input on the thickened graph. -/
def assembly (input : SingleResidueInput (D.productGrading H)) :
    MarkedMacroAssembly R (input.val.graph.uniformThicken D.period.power) M.width (M.width*2) :=
  D.closedAssembly (M.expand input) M.width
    (fun v => (List.length_map (D.sourceLabel false)).trans_le (M.leftBound (input.literalLeftLabel v)))
    (fun v => (List.length_map (D.sourceLabel true)).trans_le (M.rightBound (input.literalRightLabel v)))

end WordMenus
end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
