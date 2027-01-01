module

public import SymPlGH.Core.ParityMatrix

/-!
# Even operators on a finite graded basis

The matrices preserving parity form a subalgebra. This is the ambient
algebra in which graded gadget operators compose. Its parity matrix
belongs to the ambient algebra, but this says nothing about membership
in the smaller subalgebra spanned by an actual palette's gadgets.
-/

@[expose] public section

namespace SymPlGH

variable {F X : Type} [Field F] [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- The zero matrix is even. -/
theorem evenGradedMatrix_zero (odd : X → Bool) :
    EvenGradedMatrix (F := F) odd 0 := by
  intro i j _
  rfl

omit [Fintype X] in
/-- The identity matrix is even. -/
theorem evenGradedMatrix_one (odd : X → Bool) :
    EvenGradedMatrix (F := F) odd 1 := by
  intro i j hodd
  have hij : i ≠ j := by
    intro heq
    exact hodd (congrArg odd heq)
  simp [hij]

omit [Fintype X] [DecidableEq X] in
/-- Even matrices are closed under addition. -/
theorem evenGradedMatrix_add (odd : X → Bool)
    {A B : Matrix X X F}
    (hA : EvenGradedMatrix odd A)
    (hB : EvenGradedMatrix odd B) :
    EvenGradedMatrix odd (A + B) := by
  intro i j hodd
  simp [hA i j hodd, hB i j hodd]

omit [Fintype X] [DecidableEq X] in
/-- Even matrices are closed under scaling. -/
theorem evenGradedMatrix_smul (odd : X → Bool)
    (scalar : F) {A : Matrix X X F}
    (hA : EvenGradedMatrix odd A) :
    EvenGradedMatrix odd (scalar • A) := by
  intro i j hodd
  simp [hA i j hodd]

omit [DecidableEq X] in
/-- The product of even matrices is even. -/
theorem evenGradedMatrix_mul (odd : X → Bool)
    {A B : Matrix X X F}
    (hA : EvenGradedMatrix odd A)
    (hB : EvenGradedMatrix odd B) :
    EvenGradedMatrix odd (A * B) := by
  intro i j hodd
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : odd i = odd k
  · have hkj : odd k ≠ odd j := by
      intro h
      exact hodd (hik.trans h)
    simp [hB k j hkj]
  · simp [hA i k hik]

/-- All parity-preserving matrices form an algebra under ordinary
composition, independently of any available gadget family. -/
def evenMatrixSubalgebra (odd : X → Bool) :
    Subalgebra F (Matrix X X F) where
  carrier := {A | EvenGradedMatrix odd A}
  zero_mem' := evenGradedMatrix_zero odd
  add_mem' := by
    intro A B hA hB
    exact evenGradedMatrix_add odd hA hB
  one_mem' := evenGradedMatrix_one odd
  mul_mem' := by
    intro A B hA hB
    exact evenGradedMatrix_mul odd hA hB
  algebraMap_mem' := by
    intro scalar
    rw [Algebra.algebraMap_eq_smul_one]
    exact evenGradedMatrix_smul odd scalar
      (evenGradedMatrix_one odd)

/-- A matrix lies in the even subalgebra exactly when it is even. -/
@[simp] theorem mem_evenMatrixSubalgebra_iff
    (odd : X → Bool) (A : Matrix X X F) :
    A ∈ evenMatrixSubalgebra odd ↔ EvenGradedMatrix odd A := Iff.rfl

end SymPlGH
