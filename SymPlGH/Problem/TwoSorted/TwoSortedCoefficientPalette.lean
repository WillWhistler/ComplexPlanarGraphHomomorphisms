module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Coefficient extension of a two-sorted palette

The same typed mark labels, edge occurrences, plane promise and
interior degree laws are retained after embedding the coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}
  {F : ExactFieldPresentation} (embed : P.field.K →+* F.K)

/-- Extend the coefficients without changing either syntactic palette. -/
abbrev Presentation.coefficientExtend (P : Presentation l r)
    {F : ExactFieldPresentation} (embed : P.field.K →+* F.K) : Presentation l r where
  field := F
  block x y := embed (P.block x y)
  leftFields := P.leftFields.map (fun table => embed ∘ table)
  rightFields := P.rightFields.map (fun table => embed ∘ table)

/-- The left labels of a presentation and its coefficient extension correspond. -/
def coefficientLeftLabel :
    Fin P.leftFields.length ≃ Fin (P.coefficientExtend embed).leftFields.length :=
  finCongr (by simp [Presentation.coefficientExtend])

/-- The right labels of a presentation and its coefficient extension correspond. -/
def coefficientRightLabel :
    Fin P.rightFields.length ≃ Fin (P.coefficientExtend embed).rightFields.length :=
  finCongr (by simp [Presentation.coefficientExtend])

/-- The coefficient-extended left field at the label of a mark is the embedded field. -/
theorem coefficientLeftLabel_get (mark : Fin P.leftFields.length) (x : Fin l) :
    (P.coefficientExtend embed).leftFields.get (coefficientLeftLabel embed mark) x =
      embed (P.leftFields.get mark x) := by
  simp only [Presentation.coefficientExtend,List.get_eq_getElem,List.getElem_map,Function.comp_apply]
  rfl

/-- The coefficient-extended right field at the label of a mark is the embedded field. -/
theorem coefficientRightLabel_get (mark : Fin P.rightFields.length) (y : Fin r) :
    (P.coefficientExtend embed).rightFields.get (coefficientRightLabel embed mark) y =
      embed (P.rightFields.get mark y) := by
  simp only [Presentation.coefficientExtend,List.get_eq_getElem,List.getElem_map,Function.comp_apply]
  rfl

/-- The explicit label renumbering on each shore is a bijection of
fielded inputs, with the same graph in each direction. -/
def FieldedInput.coefficientEquiv : FieldedInput P ≃ FieldedInput (P.coefficientExtend embed) where
  toFun input := ⟨input.graph,fun v => (input.leftMarks v).map (coefficientLeftLabel embed),
    fun v => (input.rightMarks v).map (coefficientRightLabel embed)⟩
  invFun input := ⟨input.graph,fun v => (input.leftMarks v).map (coefficientLeftLabel embed).symm,
    fun v => (input.rightMarks v).map (coefficientRightLabel embed).symm⟩
  left_inv := by
    rintro ⟨graph,left,right⟩
    change FieldedInput.mk graph _ _ = FieldedInput.mk graph left right
    congr <;> funext v <;> simp [List.map_map,Function.comp_def]
  right_inv := by
    rintro ⟨graph,left,right⟩
    change FieldedInput.mk graph _ _ = FieldedInput.mk graph left right
    congr <;> funext v <;> simp [List.map_map,Function.comp_def]

/-- The residue palette of the coefficient extension, with the same orders and grades. -/
abbrev ResiduePalette.coefficientExtend (R : ResiduePalette P) :
    ResiduePalette (P.coefficientExtend embed) where
  leftOrder := R.leftOrder
  rightOrder := R.rightOrder
  leftPositive := R.leftPositive
  rightPositive := R.rightPositive
  left_grade := R.left_grade ∘ (coefficientLeftLabel embed).symm
  right_grade := R.right_grade ∘ (coefficientRightLabel embed).symm
  leftGrade_lt label := R.leftGrade_lt ((coefficientLeftLabel embed).symm label)
  rightGrade_lt label := R.rightGrade_lt ((coefficientRightLabel embed).symm label)

/-- The off-boundary residue law holds after coefficient extension exactly when it holds before. -/
theorem ResiduePalette.lawOffBoundary_coefficientEquiv (R : ResiduePalette P)
    (input : FieldedInput P) (boundary : Set (ShoreVertices input.graph.val)) :
    (R.coefficientExtend embed).LawOffBoundary (FieldedInput.coefficientEquiv embed input) boundary ↔
      R.LawOffBoundary input boundary := by
  simp [ResiduePalette.LawOffBoundary,
    FieldedInput.coefficientEquiv,List.map_map,Function.comp_def]
  rfl

/-- The coefficient-extended product of a left mark word is the embedded product. -/
theorem coefficientLeftWord_get (marks : List (Fin P.leftFields.length)) (x : Fin l) :
    gradedProductTable (P.coefficientExtend embed).leftFields (marks.map (coefficientLeftLabel embed)) x =
      embed (gradedProductTable P.leftFields marks x) := by
  simp only [gradedProductTable_apply,map_list_prod,List.map_map]
  exact congrArg (fun f => (marks.map f).prod) (funext fun mark => coefficientLeftLabel_get embed mark x)

/-- The coefficient-extended product of a right mark word is the embedded product. -/
theorem coefficientRightWord_get (marks : List (Fin P.rightFields.length)) (y : Fin r) :
    gradedProductTable (P.coefficientExtend embed).rightFields (marks.map (coefficientRightLabel embed)) y =
      embed (gradedProductTable P.rightFields marks y) := by
  simp only [gradedProductTable_apply,map_list_prod,List.map_map]
  exact congrArg (fun f => (marks.map f).prod) (funext fun mark => coefficientRightLabel_get embed mark y)

end SymPlGH.TwoSorted
