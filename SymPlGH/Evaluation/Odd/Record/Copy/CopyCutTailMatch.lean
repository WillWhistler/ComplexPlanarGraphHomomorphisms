module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutRelTail

/-!
# The tail of the cut as the merge of all the pairs after the later passage (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time, the later pairs as spectators), Lemma 13.19.

* `stepAdj_commute`: the adjoint step merge of the first pair passes a map of the later pairs beside the first pair;
* `stepAdj_beside_reindex`: the adjoint step merge beside the words and the lift, regrouped;
* `tailMatch_algebra` (matrix algebra): **the right side of the tail of the cut is the merge of all the pairs after the
  later relative passage moved past the cell word of the first code**, beside the first pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section TailMatch

variable {T P Zr ZT Q Q' : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype ZT] [DecidableEq ZT] [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']

/-- **The adjoint of the step merge of the first pair commutes with a map of the later pairs and the rest**: the step
merge `ST` is the merge `s` of the first pair beside the later pairs (`hST`), so it passes `1_T ⊗ (1_P ⊗ M)`. -/
theorem stepAdj_commute (c : P × Zr ≃ ZT) (s : Matrix (T × P) T ℂ) (ST : Matrix (T × ZT) (T × Zr) ℂ)
    (M : Matrix (Zr × Q') (Zr × Q) ℂ)
    (hST : ∀ a f b g, ST (a, f) (b, g) = s (a, (c.symm f).1) b * if (c.symm f).2 = g then 1 else 0) :
    (STᴴ ⊗ₖ (1 : Matrix Q' Q' ℂ)) *
      ((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ M)).submatrix
        (fun r : (T × ZT) × Q' => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2))))
        (fun r : (T × ZT) × Q => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) =
    ((1 : Matrix T T ℂ) ⊗ₖ M).submatrix (Equiv.prodAssoc T Zr Q') (Equiv.prodAssoc T Zr Q) *
      (STᴴ ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  ext ⟨⟨a, g⟩, q'⟩ ⟨⟨b, f⟩, q⟩
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  obtain ⟨⟨pf, zf⟩, rfl⟩ := c.surjective f
  simp only [kroneckerMap_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hST,
    Equiv.prodAssoc_apply, Equiv.symm_apply_apply, apply_ite star, star_one, star_zero, mul_ite, ite_mul,
    one_mul, mul_one, zero_mul, mul_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  conv_lhs => enter [2, x]; rw [← c.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, mul_comm]

variable {Wt Wr X C : Type} [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X]
  [Fintype C]

/-- The adjoint step merge beside the words and the lift, on regrouped coordinates. -/
theorem stepAdj_beside_reindex (ST : Matrix (T × ZT) (T × Zr) ℂ) (V : Matrix (((T × ZT) × (Wt × Wr)) × X) C ℂ) :
    ((((ST ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V).submatrix
        (fun r : (T × Zr) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id) =
      (STᴴ ⊗ₖ (1 : Matrix (Wt × (Wr × X)) (Wt × (Wr × X)) ℂ)) *
        V.submatrix (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id := by
  ext ⟨⟨a, z⟩, w, wr, x⟩ col
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, id, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, ite_and, star_one, star_zero,
    apply_ite star]

/-- **The tail of the cut is the merge of all the pairs after the later relative passage moved past the first word**
(matrix algebra): the right side of `copyCut_tail` after frame cancel, `(MRᴴ ⊗ 1) (1 ⊗ M)′ (STᴴ ⊗ 1) V`, is
`((ST MR)ᴴ ⊗ 1) (1_T ⊗ (1_P ⊗ M))′ V′`, the step merge of the first pair passing the later passage
(`stepAdj_commute`). -/
theorem tailMatch_algebra (c : P × Zr ≃ ZT) (s : Matrix (T × P) T ℂ) (ST : Matrix (T × ZT) (T × Zr) ℂ)
    (MR : Matrix (T × Zr) T ℂ) (M : Matrix (Zr × (Wt × (X × Wr))) (Zr × (Wt × (Wr × X))) ℂ)
    (V : Matrix (((T × ZT) × (Wt × Wr)) × X) C ℂ)
    (hST : ∀ a f b g, ST (a, f) (b, g) = s (a, (c.symm f).1) b * if (c.symm f).2 = g then 1 else 0) :
    ((ST * MR)ᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) *
      (((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ M)).submatrix
          (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2))))
          (fun r : (T × ZT) × (Wt × (Wr × X)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) *
        V.submatrix (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id) =
    (MRᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) *
      (((1 : Matrix T T ℂ) ⊗ₖ M).submatrix (Equiv.prodAssoc T Zr (Wt × (X × Wr)))
          (Equiv.prodAssoc T Zr (Wt × (Wr × X))) *
        ((((ST ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V).submatrix
          (fun r : (T × Zr) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id)) := by
  rw [stepAdj_beside_reindex, ← Matrix.mul_assoc _ (STᴴ ⊗ₖ _), ← stepAdj_commute c s ST M hST,
    Matrix.conjTranspose_mul, ← Matrix.mul_one (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ),
    Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end TailMatch

end SymPlGH.Evaluation.Odd.Record
