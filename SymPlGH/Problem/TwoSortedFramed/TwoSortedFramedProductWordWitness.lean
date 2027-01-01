module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductForwardFiniteQuery

/-!
# Product-word witnesses for framed finite palettes

Each enumerated framed table has an original product-word witness at a
representative degree in the common gauge period. If the framed grade
retains that whole period, the same word works at every legal degree;
this gives a fixed finite reverse word table without a shift gadget.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

set_option backward.isDefEq.respectTransparency false in
/-- The table named by a finite framed label belongs to the family
at that label's declared residue. -/
theorem framedTableField_grade_mem {α K : Type*} {order : ℕ}
    (families : Fin order → Finset (α → K))
    (label : Fin (framedTableFieldList families).length) :
    (framedTableFieldList families).get label ∈
      families (framedTableFieldGrade families label) := by
  classical
  let index : Fin (Fintype.card (FramedTableLabel families)) :=
    ⟨label.val, by simpa [framedTableFieldList] using label.isLt⟩
  let entry : FramedTableLabel families :=
    (Fintype.equivFin (FramedTableLabel families)).symm index
  have hval : (framedTableFieldList families).get label = entry.2.1 := by
    change (List.ofFn fun i : Fin (Fintype.card (FramedTableLabel families)) =>
      ((Fintype.equivFin (FramedTableLabel families)).symm i).2.1).get label = _
    rw [List.get_ofFn]
    congr 1
  have hgrade : framedTableFieldGrade families label = entry.1 := by
    rfl
  rw [hval, hgrade]
  exact entry.2.2

set_option backward.isDefEq.respectTransparency false in
/-- Every finite framed field label has a product-word witness at one
representative degree in the common gauge period. -/
theorem framedProductFieldLabel_hasWordWitness
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (label : Fin (framedTableFieldList
      (framedProductTableFinset fields originalOrder horiginal grade
        rootOrder hrootOrder hfields gauge period framedOrder)).length) :
    ∃ degree : Fin period,
      ∃ word : List (Fin fields.length),
        degree.val % framedOrder =
          (framedTableFieldGrade
            (framedProductTableFinset fields originalOrder horiginal grade
              rootOrder hrootOrder hfields gauge period framedOrder)
            label).val ∧
        gradedProductResidue fields originalOrder horiginal grade word =
          ⟨degree.val % originalOrder, Nat.mod_lt _ horiginal⟩ ∧
        (framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal grade
            rootOrder hrootOrder hfields gauge period framedOrder)).get label =
          framedNormalizedTable gauge
            (gradedProductTable fields word) degree.val := by
  let family := framedProductTableFinset fields originalOrder horiginal grade
    rootOrder hrootOrder hfields gauge period framedOrder
  have hmem := framedTableField_grade_mem family label
  change (framedTableFieldList family).get label ∈
    framedResidueTables gauge period originalOrder framedOrder
      horiginal (fun r => gradedProductTableFinset fields originalOrder
        horiginal grade rootOrder hrootOrder hfields r)
      (framedTableFieldGrade family label) at hmem
  obtain ⟨degree, hdegree, original, horiginalMem, heq⟩ :=
    (mem_framedResidueTables_iff gauge period originalOrder
      framedOrder horiginal
      (fun r => gradedProductTableFinset fields originalOrder
        horiginal grade rootOrder hrootOrder hfields r)
      (framedTableFieldGrade family label)
      ((framedTableFieldList family).get label)).mp hmem
  obtain ⟨word, hwordGrade, hwordTable⟩ :=
    (mem_gradedProductTableFinset_iff fields originalOrder horiginal
      grade rootOrder hrootOrder hfields
      ⟨degree.val % originalOrder, Nat.mod_lt _ horiginal⟩ original).mp
      horiginalMem
  refine ⟨degree, word, hdegree, hwordGrade, ?_⟩
  rw [heq, hwordTable]

/-- Evaluation of a product-word table at one colour is the
product of the corresponding scalar field entries. -/
theorem gradedProductTable_apply
    {α K : Type*} [Field K]
    (fields : List (α → K)) (word : List (Fin fields.length))
    (x : α) :
    gradedProductTable fields word x =
      ((word.map fun mark => fields.get mark x).prod) := by
  induction word with
  | nil => simp [gradedProductTable]
  | cons mark rest ih =>
      change (fields.get mark * (rest.map fields.get).prod) x =
        fields.get mark x * (rest.map (fun m => fields.get m x)).prod
      rw [Pi.mul_apply]
      exact congrArg (fun z => fields.get mark x * z) ih

end SymPlGH.TwoSorted
