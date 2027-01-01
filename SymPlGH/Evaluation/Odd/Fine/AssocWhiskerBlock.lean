module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

/-!
# The block of a left action whiskered on the right after the inverse associator (Lemma 13.19)

Lemma 13.19 (the tensor rules of the reading), Lemma 15.17.

For a reading `R_W = R_(A ▷ N) R_α` of `α⁻¹ ≫ (A ▷ N)`, with `R_(A ▷ N)` the right tensor rule of `R_A`, `R_α` the
reindexing after the reading `R_1` of the identity of `Z ⊗ (M ⊗ N)`, `R_1` the right tensor rule of the reading `E`
of the identity of `Z`, and `R_A` absorbing `E`, the entry of `R_W` at a pin is the entry of `R_A` times the identity
of the coordinates of `N` (`assocWhisker_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X Zc Mc Nc MN ZM ZMN' ZMN : Type} [Fintype X] [DecidableEq X] [Fintype Zc] [DecidableEq Zc]
  [Fintype Mc] [DecidableEq Mc] [Fintype Nc] [DecidableEq Nc] [Fintype MN] [DecidableEq MN] [Fintype ZM]
  [DecidableEq ZM] [Fintype ZMN'] [DecidableEq ZMN'] [Fintype ZMN] [DecidableEq ZMN]

/-- **The entry of the reading of `α⁻¹ ≫ (A ▷ N)` at a pin.** -/
theorem assocWhisker_entry (eMN : MN ≃ Mc × Nc) (eZM : ZM ≃ Zc × Mc) (e1 : ZMN' ≃ ZM × Nc) (e2 : ZMN ≃ Zc × MN)
    (RW : Matrix (X × MN) (X × ZMN) ℂ) (RAN : Matrix (X × MN) (X × ZMN') ℂ) (Rα : Matrix (X × ZMN') (X × ZMN) ℂ)
    (RA : Matrix (X × Mc) (X × ZM) ℂ) (R1 : Matrix (X × ZMN) (X × ZMN) ℂ) (E : Matrix (X × Zc) (X × Zc) ℂ)
    (h1 : RW = RAN * Rα) (h2 : RAN = (rtensorMat RA Nc).submatrix (Prod.map id eMN) (Prod.map id e1))
    (h3 : Rα = (1 : Matrix (X × (Zc × (Mc × Nc))) (X × (Zc × (Mc × Nc))) ℂ).submatrix
      (Prod.map id fun y => ((eZM (e1 y).1).1, ((eZM (e1 y).1).2, (e1 y).2)))
      (Prod.map id fun x => ((e2 x).1, eMN (e2 x).2)) * R1)
    (h4 : R1.submatrix (Prod.map id e2.symm) (Prod.map id e2.symm) = rtensorMat E MN)
    (h5 : RA.submatrix id (Prod.map id eZM.symm) * rtensorMat E Mc = RA.submatrix id (Prod.map id eZM.symm))
    (hA : ∀ x x' u w, x ≠ x' → RA (x, u) (x', w) = 0) (r : X) (w : MN) (k : Zc) (v : MN) :
    RW (r, w) (r, e2.symm (k, v)) =
      RA (r, (eMN w).1) (r, eZM.symm (k, (eMN v).1)) * (if (eMN w).2 = (eMN v).2 then 1 else 0) := by
  have hR1 : ∀ p k' v', R1 (p, e2.symm (k', v')) (r, e2.symm (k, v)) =
      E (p, k') (r, k) * (if v' = v then 1 else 0) := by
    intro p k' v'
    have e := congrFun (congrFun h4 (p, (k', v'))) (r, (k, v))
    simpa [rtensorMat, Matrix.one_apply] using e
  have hα : ∀ p y, Rα (p, y) (r, e2.symm (k, v)) =
      E (p, (eZM (e1 y).1).1) (r, k) * (if eMN.symm ((eZM (e1 y).1).2, (e1 y).2) = v then 1 else 0) := by
    intro p y
    rw [h3, Matrix.mul_apply, Fintype.sum_eq_single (p, e2.symm ((eZM (e1 y).1).1, eMN.symm ((eZM (e1 y).1).2,
      (e1 y).2)))]
    · rw [Matrix.submatrix_apply, hR1]
      simp [Prod.map_apply, Matrix.one_apply]
    · rintro ⟨p', x⟩ hb
      rw [Matrix.submatrix_apply, Matrix.one_apply]
      split_ifs with heq
      swap
      · rw [zero_mul]
      exfalso
      apply hb
      simp only [Prod.map_apply, id, Prod.mk.injEq] at heq
      obtain ⟨rfl, h1', h2'⟩ := heq
      refine Prod.ext rfl ?_
      apply e2.injective
      simp only [Equiv.apply_symm_apply]
      refine Prod.ext h1'.symm ?_
      apply eMN.injective
      simp only [Equiv.apply_symm_apply]
      exact h2'.symm
  have e5 := congrFun (congrFun h5 (r, (eMN w).1)) (r, (k, (eMN v).1))
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Prod.map_apply, id, rtensorMat, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e5
  rw [Finset.sum_eq_single r (fun p _ hp => Finset.sum_eq_zero fun z _ => by
    rw [hA r p _ _ (Ne.symm hp), zero_mul]) (by simp)] at e5
  rw [h1, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r (fun p _ hp => Finset.sum_eq_zero
    fun y _ => by rw [h2]; simp [rtensorMat, hA r p _ _ (Ne.symm hp)]) (by simp)]
  simp only [hα, h2, Matrix.submatrix_apply, Prod.map_apply, id, rtensorMat, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [← e5, Finset.sum_mul, ← Equiv.sum_comp eZM.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.symm_apply_eq, Prod.ext_iff, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ite_and]
  rw [Finset.sum_eq_single (eMN v).1 (fun m _ hm => Finset.sum_eq_zero fun n _ => by simp [hm]) (by simp),
    Finset.sum_eq_single (eMN v).2 (fun n _ hn' => by simp [hn']) (by simp)]
  by_cases hn : (eMN w).2 = (eMN v).2 <;> simp [hn]

/-- A matrix on `Mc` lifted to the coordinates `MN ≃ Mc × Nc` beside the identity of `Nc`. -/
def liftLeft (eMN : MN ≃ Mc × Nc) (Q : Matrix Mc Mc ℂ) : Matrix MN MN ℂ :=
  Matrix.of fun v v' => Q (eMN v).1 (eMN v').1 * (if (eMN v).2 = (eMN v').2 then 1 else 0)

end SymPlGH.Evaluation.Odd.Fine
