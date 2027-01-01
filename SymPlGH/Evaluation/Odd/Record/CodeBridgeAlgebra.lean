module

public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The relative passage of a code from a bridge with its pin cable: matrix algebra (Lemma 15.17)

Lemma 15.17 (the codes opened at the pair of slots of the cell), Lemma 15.17.

* `reindex_mul_right`: a product after a reindexing of the summed coordinates;
* `relPass_of_bridge`: **when the passage of a code after a right factor `M1` is the adjoint of the pin cable after
  `M2` (the reading of the passage of the lift after the lift passing the frame of the pins), the passage read on the
  pair and the word, relative to the pair passing the lift, after `M1` is the adjoint of the reading after `M2`.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section CodeBridge

variable {Xc I H Zp Tp W : Type} [Fintype Xc] [DecidableEq Xc] [Fintype I] [DecidableEq I] [Fintype H]
  [DecidableEq H] [Fintype Zp] [DecidableEq Zp] [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W]

/-- A product after a reindexing of the summed coordinates by an equivalence. -/
theorem reindex_mul_right (M : Matrix (Xc × I) (I × Xc) ℂ) (N : Matrix (I × Xc) H ℂ) (e : I ≃ Zp × W) :
    M.submatrix (Prod.map id e.symm) (Prod.map e.symm id) * N.submatrix (Prod.map e.symm id) id =
      (M * N).submatrix (Prod.map id e.symm) id :=
  Matrix.submatrix_mul_equiv M N _ (e.symm.prodCongr (Equiv.refl Xc)) _

/-- **The relative passage of a code from a bridge** (matrix algebra): when the passage `Q` of a code after `M1` is
the adjoint of the pin cable after `M2` (the reading `Rd` of the passage of the lift after the lift passing the frame
`F` of the pins), the passage read on the pair and the word `e`, relative to the pair passing the lift (`SP`, the
frame of the pins read on the pair by `p`), after `M1` is the adjoint of the reading after `M2`. -/
theorem relPass_of_bridge (Q : Matrix (Xc × I) (I × Xc) ℂ) (M1 M2 : Matrix (I × Xc) H ℂ) (e : I ≃ Zp × W)
    (p : Tp ≃ Zp) (Rd : Matrix ((Tp × W) × Xc) (Tp × (Xc × W)) ℂ) (F : Matrix (Xc × Tp) (Tp × Xc) ℂ)
    (SP : Matrix (Xc × Zp) (Zp × Xc) ℂ) (hF : F.submatrix (Prod.map id p.symm) (Prod.map p.symm id) = SP)
    (hSP : SPᴴ * SP = 1)
    (hBr : Q * M1 =
      ((Rd * (Fᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
        ((Equiv.refl Xc).prodCongr (e.trans (p.symm.prodCongr (Equiv.refl W))))
        ((e.trans (p.symm.prodCongr (Equiv.refl W))).prodCongr (Equiv.refl Xc)) * M2) :
    (SPᴴ ⊗ₖ (1 : Matrix W W ℂ)) *
        (Q.submatrix (Prod.map id e.symm) (Prod.map e.symm id)).submatrix (Equiv.prodAssoc Xc Zp W) id *
        M1.submatrix (Prod.map e.symm id) id =
      Rdᴴ.submatrix (fun r => (p.symm r.1.1, (r.1.2, r.2))) (fun c => ((p.symm c.1.1, c.1.2), c.2)) *
        M2.submatrix (Prod.map e.symm id) id := by
  set Q' := ((Rd * (Fᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
      ((Equiv.refl Xc).prodCongr (e.trans (p.symm.prodCongr (Equiv.refl W))))
      ((e.trans (p.symm.prodCongr (Equiv.refl W))).prodCongr (Equiv.refl Xc)) with hQ'
  have hc : (Q'.submatrix (Prod.map id e.symm) (Prod.map e.symm id)).submatrix (Equiv.prodAssoc Xc Zp W) id =
      (SP ⊗ₖ (1 : Matrix W W ℂ)) *
        Rdᴴ.submatrix (fun r => (p.symm r.1.1, (r.1.2, r.2))) (fun c => ((p.symm c.1.1, c.1.2), c.2)) := by
    rw [← hF]
    ext ⟨⟨x, z⟩, w⟩ ⟨⟨z', w'⟩, x'⟩
    simp only [hQ', Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.trans_apply, Prod.map,
      Equiv.coe_refl, id, Equiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.one_apply, star_sum, star_mul',
      star_star, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    symm
    rw [Finset.sum_comm (β := ℂ) (γ := Zp) (α := Xc)]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun (y : Xc) _ => Fintype.sum_equiv p.symm _ _ (fun z => by ring)
  have h1 := reindex_mul_right Q M1 e
  have h2 := reindex_mul_right Q' M2 e
  have h3 : (Q.submatrix (Prod.map id e.symm) (Prod.map e.symm id)).submatrix (Equiv.prodAssoc Xc Zp W) id *
      M1.submatrix (Prod.map e.symm id) id =
      (SP ⊗ₖ (1 : Matrix W W ℂ)) *
        Rdᴴ.submatrix (fun r => (p.symm r.1.1, (r.1.2, r.2))) (fun c => ((p.symm c.1.1, c.1.2), c.2)) *
        M2.submatrix (Prod.map e.symm id) id := by
    have hs : ∀ (M : Matrix (Xc × (Zp × W)) ((Zp × W) × Xc) ℂ) (N : Matrix ((Zp × W) × Xc) H ℂ),
        M.submatrix (Equiv.prodAssoc Xc Zp W) id * N = (M * N).submatrix (Equiv.prodAssoc Xc Zp W) id := by
      intro M N
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [← hc, hs, hs, h1, h2, hBr]
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hSP,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

end CodeBridge

end SymPlGH.Evaluation.Odd.Record
