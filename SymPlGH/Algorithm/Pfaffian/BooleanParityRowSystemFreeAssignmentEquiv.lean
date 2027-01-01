module

public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeEquiv

/-!
# Free Boolean coordinates for finite assignments

The parity-system equivalence uses framed Boolean lists because those
are the physical words of the elimination machine. Here it is
transported to functions on the declared finite variable set. The
transport preserves every assignment exactly once.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical BigOperators

/-- A Boolean tuple is the same data as a Boolean list with its
physical length fixed. -/
def boolTupleListEquiv (width : ℕ) :
    (Fin width → Bool) ≃
      {values : List Bool // values.length = width} where
  toFun values := ⟨List.ofFn values, by simp⟩
  invFun values index :=
    values.val[index.val]'(by rw [values.property]; exact index.isLt)
  left_inv values := by
    funext index
    simp
  right_inv values := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [values.property]
    · intro index hleft hright
      simp

/-- Every supported Boolean assignment is uniquely indexed by the
free columns of the successful triangular basis. -/
def boolBasisAddRowsFreeAssignmentEquiv
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis) :
    (Fin (boolBasisFreeCount basis) → Bool) ≃
      {assignment : Fin width → Bool //
        ∀ row ∈ rows,
          BoolParityRow.Satisfied row (List.ofFn assignment)} := by
  let terminal :
      {values : List Bool //
        values.length = width ∧
          ∀ row ∈ rows, BoolParityRow.Satisfied row values} ≃
      {assignment : Fin width → Bool //
        ∀ row ∈ rows,
          BoolParityRow.Satisfied row (List.ofFn assignment)} := {
    toFun := fun values =>
      ⟨(boolTupleListEquiv width).symm
        ⟨values.val, values.property.1⟩, by
        have hlist :
            List.ofFn ((boolTupleListEquiv width).symm
              ⟨values.val, values.property.1⟩) = values.val :=
          congrArg Subtype.val
            ((boolTupleListEquiv width).apply_symm_apply
              ⟨values.val, values.property.1⟩)
        rw [hlist]
        exact values.property.2⟩
    invFun := fun assignment =>
      ⟨List.ofFn assignment.val,
        ⟨by simp, assignment.property⟩⟩
    left_inv := by
      intro values
      apply Subtype.ext
      change List.ofFn ((boolTupleListEquiv width).symm
        ⟨values.val, values.property.1⟩) = values.val
      exact congrArg Subtype.val
        ((boolTupleListEquiv width).apply_symm_apply
          ⟨values.val, values.property.1⟩)
    right_inv := by
      intro assignment
      apply Subtype.ext
      exact (boolTupleListEquiv width).symm_apply_apply
        assignment.val }
  exact (boolTupleListEquiv (boolBasisFreeCount basis)).trans
    ((boolBasisAddRowsFreeEquiv width rows hwidth basis
      hresult).trans terminal)

/-- The finite-assignment equivalence prints exactly the same Boolean
solution as the triangular free-column back substitution. -/
theorem boolBasisAddRows_freeAssignmentEquiv_apply_list
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis)
    (free : Fin (boolBasisFreeCount basis) → Bool) :
    List.ofFn
      ((boolBasisAddRowsFreeAssignmentEquiv width rows hwidth basis
        hresult free).val) =
      boolBasisBackSubstituteFree basis (List.ofFn free) := by
  simp [boolBasisAddRowsFreeAssignmentEquiv,
    boolBasisAddRowsFreeEquiv, boolTupleListEquiv]
  apply List.ext_getElem
  · have hlen :=
      ((boolBasisAddRowsFreeEquiv width rows hwidth basis hresult)
        ⟨List.ofFn free, by simp⟩).property.1
    change (boolBasisBackSubstituteFree basis (List.ofFn free)).length =
      width at hlen
    simpa using hlen.symm
  · intro index hleft hright
    simp

/-- A restricted sum over satisfying finite assignments can be
reindexed without multiplicity by the free Boolean coordinates. -/
theorem boolBasisAddRows_sum_over_free
    {K : Type*} [AddCommMonoid K]
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis)
    (weight : (Fin width → Bool) → K) :
    (∑ assignment : Fin width → Bool,
      if ∀ row ∈ rows,
          BoolParityRow.Satisfied row (List.ofFn assignment)
      then weight assignment else 0) =
    ∑ free : Fin (boolBasisFreeCount basis) → Bool,
      weight ((boolBasisAddRowsFreeAssignmentEquiv width rows hwidth
        basis hresult free).val) := by
  classical
  let supported : (Fin width → Bool) → Prop := fun assignment =>
    ∀ row ∈ rows, BoolParityRow.Satisfied row (List.ofFn assignment)
  let e := boolBasisAddRowsFreeAssignmentEquiv width rows hwidth
    basis hresult
  calc
    _ = ∑ assignment ∈ Finset.univ.filter supported,
        weight assignment := by
          rw [Finset.sum_ite]
          simp only [Finset.sum_const_zero, add_zero]
          change (∑ assignment ∈ Finset.univ.filter supported,
            weight assignment) = _
          rfl
    _ = ∑ assignment : {a // supported a},
        weight assignment.val := by
          apply Finset.sum_subtype
          intro assignment
          simp
    _ = ∑ free : Fin (boolBasisFreeCount basis) → Bool,
        weight (e free).val := by
          exact (Fintype.sum_equiv e
            (fun free => weight (e free).val)
            (fun assignment => weight assignment.val)
            (fun _ => rfl)).symm

end SymPlGH.Algorithm.Pfaffian
