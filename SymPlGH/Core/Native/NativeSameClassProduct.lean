module

public import SymPlGH.Core.GradedRightCarryChart

/-!
# Graded COPY on a common phased class basis

The two input phases multiply pointwise. The common class width
contributes one inverse square root before normalizing the occupied
product. The split is the normalized adjoint on the same class basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- Read the entry at the diagonal physical input of a coordinate merge. -/
theorem coordinateCopy_adjoint_mul_apply {J : Type} (M : Matrix (I × I) J ℂ) (y : I) (x : J) :
    ((coordinateCopy (C := I))ᴴ * M) y x = M (y,y) x := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (y,y)]
  · simp [coordinateCopy]
  · intro p _ off
    simp [coordinateCopy,off]
  · simp

/-- Read the entry at the diagonal physical output of a coordinate split. -/
theorem mul_coordinateCopy_apply {J : Type} (M : Matrix J (I × I) ℂ) (y : J) (x : I) :
    (M * coordinateCopy (C := I)) y x = M y (x,x) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (x,x)]
  · simp [coordinateCopy]
  · intro p _ off
    simp [coordinateCopy,off]
  · simp

/-- The physical coordinate product of two common class charts
uses the same class product and the pointwise product phase. -/
theorem coordinateProduct_sameClassCharts (label : I → C) (width : ℕ) (first last : I → ℂ) :
    let A := phasedClassChart label width first
    let B := phasedClassChart label width last
    let D := phasedClassChart label width (fun i => first i * last i)
    (coordinateCopy (C := I))ᴴ * (A ⊗ₖ B) =
      (balancedCopyScale width)⁻¹ • (D * (coordinateCopy (C := C))ᴴ) := by
  intro A B D
  ext x ⟨i,j⟩
  rw [coordinateCopy_adjoint_mul_apply,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · by_cases same : j = i
    · subst j
      by_cases found : label x = i
      · simp only [A,B,D,phasedClassChart,Matrix.of_apply,found,ite_true,
          Matrix.conjTranspose_apply,coordinateCopy,star_one,mul_one]
        ring
      · simp [A,D,phasedClassChart,found]
    · by_cases found : label x = i
      · simp [A,B,phasedClassChart,found,Ne.symm same,same,coordinateCopy]
      · simp [A,phasedClassChart,found,same,coordinateCopy]
  · intro h _ off
    simp [coordinateCopy,Prod.mk.injEq,Ne.symm off]
  · simp

end SymPlGH.CopyPartition
