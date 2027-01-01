module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPackedWord
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryClosedValue
public import SymPlGH.Problem.TwoSorted.TwoSortedUniformThicken
public import SymPlGH.Problem.SplitPoweredTables
/-!
# An actual closed instance in the original palette

Thicken the original occurrences once, and graft one packed word at
each original vertex. The exact comparison includes the scalar of
each private mark, each padding slot, and each discarded host colour.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarHom SymPlGH.TwoSorted.ProductPendant
open scoped BigOperators Classical

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The source word of a left vertex, its marks read as original shore marks. -/
def leftSourceWord (input : FieldedInput D.inducedPalette) (v : Fin input.graph.val.leftVertices) :
    List (ShoreMark P false) :=
  (input.leftMarks v).map (D.sourceLabel false)

/-- The source word of a right vertex, its marks read as original shore marks. -/
def rightSourceWord (input : FieldedInput D.inducedPalette) (v : Fin input.graph.val.rightVertices) :
    List (ShoreMark P true) :=
  (input.rightMarks v).map (D.sourceLabel true)

/-- The left source word has grade congruent to the vertex degree. -/
theorem leftSourceWord_legal (input : ResidueInput D.inducedGrading) (v : Fin input.val.graph.val.leftVertices) :
    EffectiveProduct.markGrade R false (D.leftSourceWord input.val v) ≡
      input.val.graph.val.leftDegree v [MOD D.projectedOrder false] :=
  (D.sourceWord_grade false (input.val.leftMarks v)).trans (input.property.1 v)

/-- The right source word has grade congruent to the vertex degree. -/
theorem rightSourceWord_legal (input : ResidueInput D.inducedGrading) (v : Fin input.val.graph.val.rightVertices) :
    EffectiveProduct.markGrade R true (D.rightSourceWord input.val v) ≡
      input.val.graph.val.rightDegree v [MOD D.projectedOrder true] :=
  (D.sourceWord_grade true (input.val.rightMarks v)).trans (input.property.2 v)

/-- The projected value of the left source word of a vertex is the graded product of its left
    marks. -/
theorem leftSourceWord_read (input : FieldedInput D.inducedPalette)
    (v : Fin input.graph.val.leftVertices) (x : Fin n) :
    D.projectedWordValue false (D.leftSourceWord input v) x =
      gradedProductTable D.inducedPalette.leftFields (input.leftMarks v) x :=
  (D.sourceWord_value false (input.leftMarks v) x).trans (gradedProductTable_apply ..).symm

/-- The projected value of the right source word of a vertex is the graded product of its right
    marks. -/
theorem rightSourceWord_read (input : FieldedInput D.inducedPalette)
    (v : Fin input.graph.val.rightVertices) (y : Fin n) :
    D.projectedWordValue true (D.rightSourceWord input v) y =
      gradedProductTable D.inducedPalette.rightFields (input.rightMarks v) y :=
  (D.sourceWord_value true (input.rightMarks v) y).trans (gradedProductTable_apply ..).symm

/-- Pad every word to a common width and join its legal source
attachments at the original vertex. -/
def closedAssembly (input : ResidueInput D.inducedGrading) (width : ℕ)
    (leftBound : ∀ v, (D.leftSourceWord input.val v).length ≤ width)
    (rightBound : ∀ v, (D.rightSourceWord input.val v).length ≤ width) :
    MarkedMacroAssembly R (input.val.graph.uniformThicken D.period.power) width (width*2) where
  left v := D.packedWord false (D.leftSourceWord input.val v) (leftBound v)
  right v := D.packedWord true (D.rightSourceWord input.val v) (rightBound v)
  leftLegal v := by
    let v' : Fin input.val.graph.val.leftVertices := v
    have degree := GraphCode.leftDegree_uniformThicken input.val.graph.val D.period.power v'
    exact degree.symm ▸ D.packedWord_legalAt false _ (leftBound v') _ (D.leftSourceWord_legal input v')
  rightLegal v := by
    let v' : Fin input.val.graph.val.rightVertices := v
    have degree := GraphCode.rightDegree_uniformThicken input.val.graph.val D.period.power v'
    exact degree.symm ▸ D.packedWord_legalAt true _ (rightBound v') _ (D.rightSourceWord_legal input v')

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
