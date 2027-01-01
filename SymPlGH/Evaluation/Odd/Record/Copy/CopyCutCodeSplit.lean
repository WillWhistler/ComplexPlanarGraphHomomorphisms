module

public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.MixedMatrixWord

/-!
# The code part of the relative passage through a list of codes with one more code (Lemmas 15.17 and 13.19)

Lemmas 15.17 and 13.19 (the passage through a word is the successive passage through
its letters).

* `relCodeSplit` (matrix algebra): the code part of the passage relative to the pairs through `t :: ts`
  (`listRelPass_cons`: the lift passing back the first pair and the later pairs after the later pairs passed back
  through the cell word of `t`, after the opened passage of `t`) is the later pairs passing back through the lift and
  the cell word of `t` (`relCodeSplitRHS`), after the passage of `t` relative to its own pair beside the later pairs,
  `(p₁ᴴ ⊗ 1) O`; the passage of the pairs `succ(p₁, pₙ)` is undone in reverse order
  (`successiveCablePassage`, block products).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section CodeSplit

/-- A product read through a map of its rows. -/
theorem relCodeSplit_submatrix_mul {A B C D : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ) (e : D → A) :
    M.submatrix e id * N = (M * N).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

variable {X P Zr ZT Wt Wr : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype ZT] [DecidableEq ZT] [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr]

/-- Five finite sums, reordered. -/
theorem relCodeSplit_sum5 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (F : A → B → C → D → E → ℂ) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, F a b c d e =
      ∑ e : E, ∑ d : D, ∑ c : C, ∑ a : A, ∑ b : B, F a b c d e := by
  have e1 : ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, F a b c d e =
      ∑ q : A × B × C × D × E, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ e : E, ∑ d : D, ∑ c : C, ∑ a : A, ∑ b : B, F a b c d e =
      ∑ q : E × D × C × A × B, F q.2.2.2.1 q.2.2.2.2 q.2.2.1 q.2.1 q.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2.2, q.2.2.2.1, q.2.2.1, q.1, q.2.1)
      invFun := fun q => (q.2.2.2.1, q.2.2.2.2, q.2.2.1, q.2.1, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

/-- The code part: the pairs passing back through the lift and the word, after the relative passage of the code
beside the pairs. -/
def relCodeSplitRHS (c : P × Zr ≃ ZT) (pn : Matrix (X × Zr) (Zr × X) ℂ) (sw : Matrix (Wt × Zr) (Zr × Wt) ℂ)
    (Oh : Matrix ((P × X) × Wt) ((P × Wt) × X) ℂ) :
    Matrix ((ZT × X) × (Wt × Wr)) ((P × Wt) × (X × (Zr × Wr))) ℂ :=
  Matrix.of fun r q => (if r.2.2 = q.2.2.2 then 1 else 0) *
    ∑ x2 : X, ∑ w2 : Wt, ∑ z2 : Zr, star (pn (x2, z2) ((c.symm r.1.1).2, r.1.2)) *
      star (sw (w2, q.2.2.1) (z2, r.2.1)) * Oh (((c.symm r.1.1).1, x2), w2) (q.1, q.2.1)

/-- **The code part of the relative passage through `t :: ts`** (Lemma 13.19): the passage of the first pair and the
later pairs back past the lift, after the regrouping step and the opened passage of `t` beside the later pairs, is
the later pairs passing back through the lift and the cell word of `t` after the passage of `t` relative to its own
pair. -/
theorem relCodeSplit (c : P × Zr ≃ ZT) (p1 : Matrix (X × P) (P × X) ℂ) (pn : Matrix (X × Zr) (Zr × X) ℂ)
    (sw : Matrix (Wt × Zr) (Zr × Wt) ℂ) (O : Matrix (X × (P × Wt)) ((P × Wt) × X) ℂ) :
    (((successiveCablePassage p1 pn).submatrix (Prod.map id c.symm) (Prod.map c.symm id))ᴴ ⊗ₖ
        (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)) *
      (((1 : Matrix X X ℂ) ⊗ₖ
          (ofEquiv (((Equiv.refl P).prodCongr (Equiv.prodAssoc Zr Wt Wr)).trans
            ((Equiv.prodAssoc P Zr (Wt × Wr)).symm.trans (c.prodCongr (Equiv.refl (Wt × Wr))))) *
          ((1 : Matrix P P ℂ) ⊗ₖ (swᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ))) *
          ofEquiv ((Equiv.prodAssoc P Wt (Zr × Wr)).trans
            ((Equiv.refl P).prodCongr (Equiv.prodAssoc Wt Zr Wr).symm)))) *
        (O ⊗ₖ (1 : Matrix (Zr × Wr) (Zr × Wr) ℂ)).submatrix (Equiv.prodAssoc X (P × Wt) (Zr × Wr)).symm
          (Equiv.prodAssoc (P × Wt) X (Zr × Wr)).symm).submatrix (Equiv.prodAssoc X ZT (Wt × Wr)) id =
      relCodeSplitRHS (Wr := Wr) c pn sw ((p1ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) * O.submatrix (Equiv.prodAssoc X P Wt) id) := by
  rw [ofEquiv_mul, mul_ofEquiv, ← relCodeSplit_submatrix_mul]
  ext ⟨⟨zt, x⟩, w, v⟩ ⟨⟨p, w1⟩, x1, z1, v1⟩
  obtain ⟨⟨p0, z0⟩, rfl⟩ : ∃ q, c q = zt := ⟨c.symm zt, c.apply_symm_apply zt⟩
  rw [Matrix.mul_apply]
  simp only [relCodeSplitRHS, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, ofEquiv_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, id, Equiv.refl_apply,
    Equiv.symm_apply_apply, successiveCablePassage, passageBlock, Prod.mk.injEq]
  simp_rw [← c.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_and, Equiv.symm_symm, Finset.sum_ite_irrel, Finset.sum_const_zero, star_sum,
    star_mul']
  split_ifs with hv
  · subst hv
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    refine (relCodeSplit_sum5 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
    ring
  · rfl

end CodeSplit

end SymPlGH.Evaluation.Odd.Record
