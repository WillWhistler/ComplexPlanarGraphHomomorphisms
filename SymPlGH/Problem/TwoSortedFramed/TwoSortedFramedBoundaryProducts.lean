module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Product labels at the private vertices of a framed graph

Any legal original word gives one finite framed label. Conversely a
framed mark word can be read at one label of the same grade, so an
actual word-generated shift realizes the entire private field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

private theorem exists_framedProductWordLabel {A K : Type} [Finite A] [Field K]
    (fields : List (A → K))
    (order : ℕ) (positive : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (rootPositive : 0 < rootOrder)
    (roots : ∀ mark : Fin fields.length, ∀ x : A,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : A → K) (period sigma : ℕ)
    (periodPositive : 0 < period) (sigmaPositive : 0 < sigma)
    (orderDvd : order ∣ period) (sigmaDvd : sigma ∣ period)
    (gaugeOrder : ∀ x, gauge x ^ period = 1)
    (degree : ℕ) (marks : List (Fin fields.length))
    (legal : gradedProductResidue fields order positive grade marks =
      ⟨degree % order,Nat.mod_lt _ positive⟩) :
    let families := framedProductTableFinset fields order positive grade
      rootOrder rootPositive roots gauge period sigma
    ∃ target : Fin (framedTableFieldList families).length,
      (framedTableFieldGrade families target).val = degree % sigma ∧
      (framedTableFieldList families).get target =
        framedNormalizedTable gauge (gradedProductTable fields marks) degree := by
  let base := gradedProductTableFinset fields order positive grade rootOrder rootPositive roots
  let table := gradedProductTable fields marks
  have member : table ∈ base ⟨degree % order,Nat.mod_lt _ positive⟩ :=
    (mem_gradedProductTableFinset_iff fields order positive grade rootOrder rootPositive roots _ _).mpr
      ⟨marks,legal,rfl⟩
  have normalized := framedNormalizedTable_mem_residue gauge period order sigma
    periodPositive positive sigmaPositive orderDvd sigmaDvd gaugeOrder base degree table member
  let families := framedProductTableFinset fields order positive grade
    rootOrder rootPositive roots gauge period sigma
  obtain ⟨target,gt,rt⟩ :=
    exists_framedTableFieldLabel families _ _ normalized
  exact ⟨target,congrArg Fin.val gt,rt⟩

private theorem exists_label_of_framedWord {A K : Type} [Field K]
    {sigma : ℕ} (positive : 0 < sigma) (families : Fin sigma → Finset (A → K))
    (unit : (1 : A → K) ∈ families ⟨0,positive⟩)
    (closed : ∀ a b first second, first ∈ families a → second ∈ families b →
      first * second ∈ families ⟨(a.val + b.val) % sigma,Nat.mod_lt _ positive⟩)
    (marks : List (Fin (framedTableFieldList families).length)) :
    ∃ target : Fin (framedTableFieldList families).length,
      (framedTableFieldGrade families target).val =
        (marks.map fun mark => (framedTableFieldGrade families mark).val).sum % sigma ∧
      (framedTableFieldList families).get target = gradedProductTable (framedTableFieldList families) marks := by
  let grade := framedTableFieldGrade families
  have member (word : List (Fin (framedTableFieldList families).length)) :
      gradedProductTable (framedTableFieldList families) word ∈
        families ⟨(word.map fun mark => (grade mark).val).sum % sigma,Nat.mod_lt _ positive⟩ := by
    induction word with
    | nil =>
      simpa [gradedProductTable] using unit
    | cons m rest ih =>
      let a := grade m
      let b : Fin sigma := ⟨(rest.map fun mark => (grade mark).val).sum % sigma,Nat.mod_lt _ positive⟩
      have multiply := closed a b _ _ (framedTableField_grade_mem families m) ih
      have same : ((a.val + b.val) % sigma) =
          ((m :: rest).map (fun mark => (grade mark).val)).sum % sigma := by
        simp only [a,b,List.map_cons,List.sum_cons]
        rw [Nat.add_mod,(Nat.mod_mod _ sigma),← Nat.add_mod]
      simpa only [same,gradedProductTable,List.map_cons,List.prod_cons] using multiply
  obtain ⟨target,g,t⟩ := exists_framedTableFieldLabel families _ _ (member marks)
  exact ⟨target,congrArg Fin.val g,t⟩

namespace FramedProductData

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (D : FramedProductData P R)

private theorem exists_leftLabel_of_word (degree : ℕ) (marks : List (Fin P.leftFields.length))
    (legal : (marks.map R.left_grade).sum % R.leftOrder = degree % R.leftOrder) :
    ∃ label : Fin D.presentation.leftFields.length,
      D.residuePalette.left_grade label = degree % D.leftFramedOrder ∧
      D.presentation.leftFields.get label =
        framedNormalizedTable D.leftGauge (gradedProductTable P.leftFields marks) degree := by
  exact exists_framedProductWordLabel P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark,R.leftGrade_lt mark⟩) D.leftRootOrder D.leftRootPositive
    D.leftRootOrZero D.leftGauge D.leftPeriod D.leftFramedOrder D.leftPeriodPositive
    D.leftFramedPositive D.leftOriginalPeriod (D.leftFramedDivides.trans D.leftOriginalPeriod)
    D.leftGaugeOrder degree marks (Fin.ext legal)

private theorem exists_rightLabel_of_word (degree : ℕ) (marks : List (Fin P.rightFields.length))
    (legal : (marks.map R.right_grade).sum % R.rightOrder = degree % R.rightOrder) :
    ∃ label : Fin D.presentation.rightFields.length,
      D.residuePalette.right_grade label = degree % D.rightFramedOrder ∧
      D.presentation.rightFields.get label =
        framedNormalizedTable D.rightGauge (gradedProductTable P.rightFields marks) degree := by
  exact exists_framedProductWordLabel P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark,R.rightGrade_lt mark⟩) D.rightRootOrder D.rightRootPositive
    D.rightRootOrZero D.rightGauge D.rightPeriod D.rightFramedOrder D.rightPeriodPositive
    D.rightFramedPositive D.rightOriginalPeriod (D.rightFramedDivides.trans D.rightOriginalPeriod)
    D.rightGaugeOrder degree marks (Fin.ext legal)

/-- Collapse an arbitrary framed mark word to one official label at
its total residue. The empty word is included. -/
theorem exists_leftLabel_of_framedWord (marks : List (Fin D.presentation.leftFields.length)) :
    ∃ label : Fin D.presentation.leftFields.length,
      D.residuePalette.left_grade label =
        (marks.map D.residuePalette.left_grade).sum % D.leftFramedOrder ∧
      D.presentation.leftFields.get label = gradedProductTable D.presentation.leftFields marks := by
  let grade (mark : Fin P.leftFields.length) : Fin R.leftOrder := ⟨R.left_grade mark,R.leftGrade_lt mark⟩
  have unit : (1 : Fin l → P.field.K) ∈ D.leftFamilies ⟨0,D.leftFramedPositive⟩ :=
    one_mem_framedProductTableFinset P.leftFields R.leftOrder R.leftPositive grade D.leftRootOrder
      D.leftRootPositive D.leftRootOrZero D.leftGauge D.leftPeriod D.leftFramedOrder
      D.leftPeriodPositive D.leftFramedPositive
  have closed := framedProductTableFinset_mul_closed P.leftFields R.leftOrder R.leftPositive grade
    D.leftRootOrder D.leftRootPositive D.leftRootOrZero D.leftGauge D.leftPeriod D.leftFramedOrder
    D.leftPeriodPositive D.leftFramedPositive D.leftOriginalPeriod
    (D.leftFramedDivides.trans D.leftOriginalPeriod) D.leftGaugeOrder
  exact exists_label_of_framedWord D.leftFramedPositive D.leftFamilies unit closed marks

/-- The right-shore collapse retains the declared right residue. -/
theorem exists_rightLabel_of_framedWord (marks : List (Fin D.presentation.rightFields.length)) :
    ∃ label : Fin D.presentation.rightFields.length,
      D.residuePalette.right_grade label =
        (marks.map D.residuePalette.right_grade).sum % D.rightFramedOrder ∧
      D.presentation.rightFields.get label = gradedProductTable D.presentation.rightFields marks := by
  let grade (mark : Fin P.rightFields.length) : Fin R.rightOrder := ⟨R.right_grade mark,R.rightGrade_lt mark⟩
  have unit : (1 : Fin r → P.field.K) ∈ D.rightFamilies ⟨0,D.rightFramedPositive⟩ :=
    one_mem_framedProductTableFinset P.rightFields R.rightOrder R.rightPositive grade D.rightRootOrder
      D.rightRootPositive D.rightRootOrZero D.rightGauge D.rightPeriod D.rightFramedOrder
      D.rightPeriodPositive D.rightFramedPositive
  have closed := framedProductTableFinset_mul_closed P.rightFields R.rightOrder R.rightPositive grade
    D.rightRootOrder D.rightRootPositive D.rightRootOrZero D.rightGauge D.rightPeriod D.rightFramedOrder
    D.rightPeriodPositive D.rightFramedPositive D.rightOriginalPeriod
    (D.rightFramedDivides.trans D.rightOriginalPeriod) D.rightGaugeOrder
  exact exists_label_of_framedWord D.rightFramedPositive D.rightFamilies unit closed marks

set_option backward.isDefEq.respectTransparency false in
/-- Every original legal product placement is represented on the
same graph by framed labels, retaining the unmarked terminals. -/
theorem exists_framedBoundary_of_original_sameGraph (G : ResidueBoundaryGadget R word)
    (bare : G.UnmarkedTerminals) :
    ∃ H : ResidueBoundaryGadget D.residuePalette word,
      H.input.graph = G.input.graph ∧ HEq H.ports G.ports ∧
      H.UnmarkedTerminals ∧ ∀ colour,
        H.tensor colour = D.exposedGauge (D.boundaryGaugePattern G) colour * G.tensor colour := by
  let g := G.input.graph.val
  choose lmark lgrade lread using
    (fun v (privateVertex : Sum.inl v ∉ Set.range G.ports) =>
      D.exists_leftLabel_of_word (g.leftDegree v) (G.input.leftMarks v) (G.legal.1 v privateVertex))
  choose rmark rgrade rread using
    (fun v (privateVertex : Sum.inr v ∉ Set.range G.ports) =>
      D.exists_rightLabel_of_word (g.rightDegree v) (G.input.rightMarks v) (G.legal.2 v privateVertex))
  let left (v : Fin g.leftVertices) : List (Fin D.presentation.leftFields.length) :=
    if interior : Sum.inl v ∉ Set.range G.ports then [lmark v interior] else []
  let right (v : Fin g.rightVertices) : List (Fin D.presentation.rightFields.length) :=
    if interior : Sum.inr v ∉ Set.range G.ports then [rmark v interior] else []
  have legal : D.residuePalette.LawOffBoundary ⟨G.input.graph,left,right⟩ (Set.range G.ports) := by
    constructor
    · intro v interior
      change ((left v).map D.residuePalette.left_grade).sum % D.leftFramedOrder = g.leftDegree v % D.leftFramedOrder
      simp only [left,dite_eq_left interior,List.map_singleton,List.sum_singleton,lgrade,
        Nat.mod_mod]
    · intro v interior
      change ((right v).map D.residuePalette.right_grade).sum % D.rightFramedOrder = g.rightDegree v % D.rightFramedOrder
      simp only [right,dite_eq_left interior,List.map_singleton,List.sum_singleton,rgrade,
        Nat.mod_mod]
  let H : ResidueBoundaryGadget D.residuePalette word := G.retableOnGraph left right legal
  have unmarked : H.UnmarkedTerminals := by
    constructor
    · intro v terminal
      change Sum.inl v ∈ Set.range G.ports at terminal
      change left v = []
      exact dite_eq_right (not_not_intro terminal)
    · intro v terminal
      change Sum.inr v ∈ Set.range G.ports at terminal
      change right v = []
      exact dite_eq_right (not_not_intro terminal)
  refine ⟨H,rfl,HEq.rfl,unmarked,D.tensor_retableOnGraph_eq_exposedGauge_mul G left right legal bare unmarked ?_ ?_⟩
  · intro v interior x
    have read : gradedProductTable D.presentation.leftFields (left v) x =
        framedNormalizedTable D.leftGauge (gradedProductTable P.leftFields (G.input.leftMarks v))
          (g.leftDegree v) x := by
      simp only [left,dite_eq_left interior,gradedProductTable,List.map_singleton,List.prod_singleton,lread v interior]
    rw [read]
    exact (framedNormalizedTable_mul_gauge D.leftGauge
      (gradedProductTable P.leftFields (G.input.leftMarks v)) D.leftPeriod (g.leftDegree v)
      D.leftPeriodPositive D.leftGaugeOrder x).symm
  · intro v interior y
    have read : gradedProductTable D.presentation.rightFields (right v) y =
        framedNormalizedTable D.rightGauge (gradedProductTable P.rightFields (G.input.rightMarks v))
          (g.rightDegree v) y := by
      simp only [right,dite_eq_left interior,gradedProductTable,List.map_singleton,List.prod_singleton,rread v interior]
    rw [read]
    exact (framedNormalizedTable_mul_gauge D.rightGauge
      (gradedProductTable P.rightFields (G.input.rightMarks v)) D.rightPeriod (g.rightDegree v)
      D.rightPeriodPositive D.rightGaugeOrder y).symm

/-- The framed read with the original exposed gauge. -/
theorem exists_framedBoundary_of_original (G : ResidueBoundaryGadget R word)
    (bare : G.UnmarkedTerminals) :
    ∃ H : ResidueBoundaryGadget D.residuePalette word,
      H.UnmarkedTerminals ∧ ∀ colour,
        H.tensor colour = D.exposedGauge (D.boundaryGaugePattern G) colour * G.tensor colour := by
  obtain ⟨H,_,_,unmarked,read⟩ := D.exists_framedBoundary_of_original_sameGraph G bare
  exact ⟨H,unmarked,read⟩

end FramedProductData
end SymPlGH.TwoSorted
