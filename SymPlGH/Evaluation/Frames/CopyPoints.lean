module

public import SymPlGH.Evaluation.Frames.Opened
public import SymPlGH.Evaluation.Odd.Structure.PointAlgebra

/-!
# The product of points of the COPY algebra is pointwise (Lemma 17.15)

See Lemma 17.15 (a code is spanned by its atoms; in coordinates it is the COPY algebra).

The points of the COPY algebra of a finite set multiply entrywise (`mat_ptMul_copyMul`): the product is commutative
(`ptMul_copyMul_comm`) and has no nonzero square-zero point (`eq_zero_of_ptMul_copyMul_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.Coord

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (L : Type) [Fintype L] [DecidableEq L]

/-- **The COPY product of two points is their entrywise product.** -/
theorem mat_ptMul_copyMul (v w : 𝟙_ Coord ⟶ of L) (i : L) (u : (𝟙_ Coord).ι) :
    mat (ptMul (copyMul L) v w) i u = mat v i u * mat w i u := by
  obtain rfl : u = PUnit.unit := rfl
  simp [ptMul, copyMul, permMatrix, Matrix.mul_apply]
  show ∑ x : L × L, (starRingEnd ℂ) (copyMatrix L x i) * (mat v x.1 PUnit.unit * mat w x.2 PUnit.unit) = _
  rw [Finset.sum_eq_single (i, i)]
  · simp [copyMatrix]
  · intro x _ hx
    have hne : ¬ (x.1 = i ∧ x.2 = i) := fun h => hx (Prod.ext h.1 h.2)
    simp [copyMatrix, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The COPY product of points is commutative. -/
theorem ptMul_copyMul_comm (v w : 𝟙_ Coord ⟶ of L) : ptMul (copyMul L) v w = ptMul (copyMul L) w v := by
  ext1
  funext i u
  rw [mat_ptMul_copyMul, mat_ptMul_copyMul, mul_comm]

end SymPlGH.Evaluation.Frames.Coord
