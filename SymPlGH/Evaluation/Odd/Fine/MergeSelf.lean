module

public import SymPlGH.Evaluation.Odd.Fine.MergePass

/-!
# The merges carry the self-passage of a code to the exchange of its copies (Section 15)

Lemma 15.16 (under the merges, the product, unit and passages of `K_i` are
the coordinate COPY, its unit and the exchange of copies).

A unitary on the reference beside the second of two copies, passed literally, conjugates the exchange of
the copies to the exchange (`rtensor_swap_ltensor_literal`). With the merge identity for the line of a code
(`merge_swap_eq`) and the interchange of the two tensor rules, the merges on both factors carry the
self-passage of the code to the exchange of its copies (`merge_self_swap_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

/-- The merges carry the literal self-passage of a code to the swap of its copies. -/
theorem rtensor_swap_ltensor_literal {K A C : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] (N : Matrix (K × C) (K × A) ℂ) (hN : N * Nᴴ = 1) :
    rtensorMat N C * ((1 : Matrix K K ℂ) ⊗ₖ swapMat C A) *
        ltensorMat (coordinateCodeExchange (D := K) (X := C)) Nᴴ =
      (1 : Matrix K K ℂ) ⊗ₖ swapMat C C := by
  ext ⟨k', c1, c2⟩ ⟨k, d1, d2⟩
  have hNe := congrFun (congrFun hN (k', c1)) (k, d2)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq] at hNe
  simp only [ltensorMat, passInMat, rtensorMat, coordinateCodeExchange, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, swapMat, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, Prod.mk.injEq, ite_and, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, apply_ite star, star_one, star_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have e : ∀ x x1 x2, (if c2 = x1 then N (k', c1) (x, x2) else 0) *
      (if d1 = x1 then star (N (k, d2) (x, x2)) else 0) =
      if x1 = c2 then (if c2 = d1 then N (k', c1) (x, x2) * star (N (k, d2) (x, x2)) else 0) else 0 := by
    intro x x1 x2
    by_cases h1 : x1 = c2 <;> by_cases h2 : c2 = d1 <;> simp_all [eq_comm]
  simp only [e, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : c2 = d1
  · simp only [h, ite_true]
    rw [hNe]
    by_cases h3 : k' = k <;> by_cases h4 : c1 = d2 <;> simp [h3, h4]
  · simp [h]

end SymPlGH.Evaluation.Odd.Fine
