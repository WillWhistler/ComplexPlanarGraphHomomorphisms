module

public import SymPlGH.Evaluation.Odd.Fine.MergeSelf

/-!
# The merges carry the COPY of the copies to the COPY of the points (Section 15)

See Section 15.

The merges on both factors of the COPY of the copies, after the merge, are the COPY of the points of the
code (`merge_copy_eq`): the coordinate idempotents of one slot are orthogonal (`slotIdem_mul_points`) and
sum over the slots to the unit (`sum_slotIdem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

set_option maxHeartbeats 400000 in
/-- **The merges carry the COPY of the copies to the COPY of the points** (Lemma 15.16). -/
theorem merge_copy_eq (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s₀ : σ) :
    rtensorMat (codeMergeMat R s₀)ᴴ (F.X s₀) *
        ltensorMat (coordinateCodeExchange (D := Fin k) (X := Fin (F.slotCount sort s₀))) (codeMergeMat R s₀)ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := Fin (F.slotCount sort s₀))) *
        codeMergeMat R s₀ =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := F.X s₀) := by
  set H := fun (a : Fin (F.slotCount sort s₀)) (x : F.X s₀) => rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x)
  have hmul : ∀ a x2 x k1 k₀, ∑ k', star (H a x2 k' k1) * H a x k' k₀ =
      if x2 = x then H a x k1 k₀ else 0 := by
    intro a x2 x k1 k₀
    have e : (∑ k', star (H a x2 k' k1) * H a x k' k₀) = ((H a x2)ᴴ * H a x) k1 k₀ := by
      simp [Matrix.mul_apply]
    rw [e]
    change ((rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x2))ᴴ *
      rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x)) k1 k₀ = _
    rw [slotIdem_herm R s₀ a x2, slotIdem_mul_points R s₀ a x2 x]
    by_cases h : x2 = x
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false, Matrix.zero_apply]
  have hsum : ∀ x k'' k₀, ∑ a, H a x k'' k₀ = if k'' = k₀ then 1 else 0 := by
    intro x k'' k₀
    have h := congrFun (congrFun (sum_slotIdem R full s₀ x) k'') k₀
    rw [Matrix.sum_apply] at h
    rw [h, Matrix.one_apply]
  have hN : ∀ (a : Fin k × Fin (F.slotCount sort s₀)) (b : Fin k × F.X s₀),
      codeMergeMat R s₀ a b = H a.2 b.2 a.1 b.1 := fun _ _ => rfl
  clear_value H
  have step : ltensorMat (coordinateCodeExchange (D := Fin k) (X := Fin (F.slotCount sort s₀)))
        (codeMergeMat R s₀)ᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := Fin (F.slotCount sort s₀))) *
        codeMergeMat R s₀ =
      rtensorMat (codeMergeMat R s₀) (F.X s₀) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := F.X s₀)) := by
    ext ⟨k1, a1, x2⟩ ⟨k₀, x⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [ltensorMat, passInMat, rtensorMat, coordinateCodeExchange, coordinateCopy, hN, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Prod.mk.injEq, ite_and]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact hmul a1 x2 x k1 k₀
  rw [Matrix.mul_assoc (rtensorMat _ _), Matrix.mul_assoc (rtensorMat _ _), step,
    ← Matrix.mul_assoc, ← rtensorMat_mul, (codeMergeMat_unitary R full s₀).1, rtensorMat_one, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Fine
