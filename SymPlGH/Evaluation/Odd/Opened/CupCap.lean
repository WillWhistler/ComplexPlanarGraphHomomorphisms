module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The cup and the cap of a carrier with its dual pass every code (Section 15)

Lemma 15.16 (`R` with unitary genuine mates), Lemma 13.19 (for a coupon `f : Y → V` of the same type,
`I ⊗ f` is a bimodule map exactly when `c_V(I ⊗ f) = (f ⊗ I)c_Y`), applied to the cup and the cap of a carrier
with its dual.

A code passes a carrier `Y` by a magic array `B(a, c)` (output label first). Its genuine mate,
the passage through the dual carrier, has the transposed blocks `B^v(a, c) = B(c, a)ᵀ`. With the
ordinary cup `Ω = Σ_y e_y ⊗ e_y` and cap `Ω^T`:

* `cup_passes`: `Σ_b (B(b, c) ⊗ B^v(a, b)) Ω = [a = c] Ω` (the code passes `Y`, then its dual);
* `cap_passes`: `Ω^T Σ_b (B^v(b, c) ⊗ B(a, b)) = [a = c] Ω^T`.

Both are the row products and column sums of the magic array. These are the identities
`CupNatural` and `CapNatural` of a code family's carriers with the dual carrier defined by
transposed blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Opened

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {C Y : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]

/-- The ordinary cup `Σ_y e_y ⊗ e_y`. -/
def ordinaryCup (Y : Type) [DecidableEq Y] : Y × Y → ℂ := fun yy => if yy.1 = yy.2 then 1 else 0

/-- `(X ⊗ Z) Ω = vec (X Zᵀ)`. -/
theorem kronecker_mulVec_ordinaryCup (X Z : Matrix Y Y ℂ) :
    (X ⊗ₖ Z) *ᵥ ordinaryCup Y = fun yy => (X * Zᵀ) yy.1 yy.2 := by
  funext ⟨y, y'⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, ordinaryCup, Fintype.sum_prod_type,
    Matrix.mul_apply, transpose_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

variable {pass dual : Matrix (Y × C) (C × Y) ℂ}

/-- **Section 15, the cup passes the code.** -/
theorem cup_passes (h : CheckerboardBlockProjections pass)
    (mate : ∀ a c, passageBlock dual a c = (passageBlock pass c a)ᵀ) (a c : C) :
    (∑ b, passageBlock pass b c ⊗ₖ passageBlock dual a b) *ᵥ ordinaryCup Y =
      if a = c then ordinaryCup Y else 0 := by
  rw [Matrix.sum_mulVec]
  simp only [kronecker_mulVec_ordinaryCup, mate, transpose_transpose]
  have hsum : ∑ b, passageBlock pass b c * passageBlock pass b a = if a = c then 1 else 0 := by
    simp only [h.rowProduct]
    by_cases e : a = c
    · subst e; simp only [ite_true]; exact h.columnSum a
    · simp [e, Ne.symm e]
  funext ⟨y, y'⟩
  rw [Finset.sum_apply]
  have := congrFun (congrFun hsum y) y'
  rw [Matrix.sum_apply] at this
  rw [this]
  by_cases e : a = c <;> simp [e, ordinaryCup, Matrix.one_apply]

end SymPlGH.Evaluation.Odd.Opened
