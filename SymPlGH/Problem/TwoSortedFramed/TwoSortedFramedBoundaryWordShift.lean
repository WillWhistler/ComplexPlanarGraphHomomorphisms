module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryProducts

/-!
# Word-generated shifts at open framed boundaries

The exact shift lookup used by the closed reduction applies to
arbitrary products at the private vertices. Exposed vertices keep
their degree and field-free status.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductShiftWords

open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  {D : FramedProductData P R}

set_option backward.isDefEq.respectTransparency false in
/-- An actual word-generated shift realizes any framed product on
the same ordered graph. The sole tensor correction is the exposed
degree gauge. -/
theorem exists_originalBoundary_of_framed (S : FramedProductShiftWords D)
    (H : ResidueBoundaryGadget D.residuePalette word)
    (bare : H.UnmarkedTerminals) :
    ∃ G : ResidueBoundaryGadget R word,
      G.UnmarkedTerminals ∧ ∀ colour,
        H.tensor colour = D.exposedGauge (D.boundaryGaugePattern H) colour * G.tensor colour := by
  let g := H.input.graph.val
  obtain ⟨leftTable,hleft⟩ := S.exists_leftTable P R D
  obtain ⟨rightTable,hright⟩ := S.exists_rightTable P R D
  have leftChoice (v : Fin g.leftVertices) (privateVertex : Sum.inl v ∉ Set.range H.ports) :
      ∃ marks : List (Fin P.leftFields.length),
        (marks.map R.left_grade).sum % R.leftOrder = g.leftDegree v % R.leftOrder ∧
        ∀ x, gradedProductTable P.leftFields marks x =
          Mul.mul (α := P.field.K)
            (gradedProductTable D.presentation.leftFields (H.input.leftMarks v) x)
            (D.leftGauge x ^ g.leftDegree v) := by
    obtain ⟨mark,grade,table⟩ := D.exists_leftLabel_of_framedWord (H.input.leftMarks v)
    have gradeAtDegree := grade.trans (H.legal.1 v privateVertex)
    obtain ⟨degreeRead,valueRead⟩ := hleft (g.leftDegree v) mark gradeAtDegree
    let marks := leftTable ⟨g.leftDegree v % D.leftPeriod,Nat.mod_lt _ D.leftPeriodPositive⟩ mark
    refine ⟨marks,congrArg Fin.val degreeRead,?_⟩
    intro x
    rw [← table]
    exact valueRead x
  have rightChoice (v : Fin g.rightVertices) (privateVertex : Sum.inr v ∉ Set.range H.ports) :
      ∃ marks : List (Fin P.rightFields.length),
        (marks.map R.right_grade).sum % R.rightOrder = g.rightDegree v % R.rightOrder ∧
        ∀ y, gradedProductTable P.rightFields marks y =
          Mul.mul (α := P.field.K)
            (gradedProductTable D.presentation.rightFields (H.input.rightMarks v) y)
            (D.rightGauge y ^ g.rightDegree v) := by
    obtain ⟨mark,grade,table⟩ := D.exists_rightLabel_of_framedWord (H.input.rightMarks v)
    have gradeAtDegree := grade.trans (H.legal.2 v privateVertex)
    obtain ⟨degreeRead,valueRead⟩ := hright (g.rightDegree v) mark gradeAtDegree
    let marks := rightTable ⟨g.rightDegree v % D.rightPeriod,Nat.mod_lt _ D.rightPeriodPositive⟩ mark
    refine ⟨marks,congrArg Fin.val degreeRead,?_⟩
    intro y
    rw [← table]
    exact valueRead y
  choose lword lgrade lread using leftChoice
  choose rword rgrade rread using rightChoice
  let left (v : Fin g.leftVertices) : List (Fin P.leftFields.length) :=
    if interior : Sum.inl v ∉ Set.range H.ports then lword v interior else []
  let right (v : Fin g.rightVertices) : List (Fin P.rightFields.length) :=
    if interior : Sum.inr v ∉ Set.range H.ports then rword v interior else []
  have legal : R.LawOffBoundary ⟨H.input.graph,left,right⟩ (Set.range H.ports) := by
    constructor
    · intro v interior
      change ((left v).map R.left_grade).sum % R.leftOrder = g.leftDegree v % R.leftOrder
      simp only [left,dite_eq_left interior,lgrade]
    · intro v interior
      change ((right v).map R.right_grade).sum % R.rightOrder = g.rightDegree v % R.rightOrder
      simp only [right,dite_eq_left interior,rgrade]
  let G : ResidueBoundaryGadget R word := H.retableOnGraph left right legal
  have unmarked : G.UnmarkedTerminals := by
    constructor
    · intro v terminal
      change Sum.inl v ∈ Set.range H.ports at terminal
      change left v = []
      exact dite_eq_right (not_not_intro terminal)
    · intro v terminal
      change Sum.inr v ∈ Set.range H.ports at terminal
      change right v = []
      exact dite_eq_right (not_not_intro terminal)
  have legalBack : D.residuePalette.LawOffBoundary
      ⟨G.input.graph,H.input.leftMarks,H.input.rightMarks⟩ (Set.range G.ports) := H.legal
  have unmarkedBack : (G.retableOnGraph H.input.leftMarks H.input.rightMarks legalBack).UnmarkedTerminals := bare
  refine ⟨G,unmarked,?_⟩
  intro colour
  have read := D.tensor_retableOnGraph_eq_exposedGauge_mul G _ _ legalBack unmarked unmarkedBack
    (fun v hv x => by
      change Sum.inl v ∉ Set.range H.ports at hv
      have row : G.input.leftMarks v = lword v hv := dite_eq_left hv
      rw [row]
      exact lread v hv x)
    (fun v hv y => by
      change Sum.inr v ∉ Set.range H.ports at hv
      have row : G.input.rightMarks v = rword v hv := dite_eq_left hv
      rw [row]
      exact rread v hv y)
    colour
  exact read

end SymPlGH.TwoSorted.FramedProductShiftWords
