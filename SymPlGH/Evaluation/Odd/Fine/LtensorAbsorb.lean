module

public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStepStar

/-!
# A map moved past a word, absorbing a projection on its source (matrix algebra)

Lemma 15.17 (the passages through a word, cabled), Lemma 13.19.

* `Fine.ltensorMat_mul_of_unitary`: moving two maps past a word by a unitary passage is moving their product;
* `Fine.ltensorMat_conjTranspose`: the adjoint of a moved map is the moved adjoint;
* `Fine.ltensorMat_absorb_adj`: **if `g E = g` for a Hermitian `E`, then `ltensor E` fixes the columns of
  `(ltensor g)ᴴ`**;
* `Fine.ltensorMat_rtensorMat_apply`: a map beside a spectator, moved past a word, is the moved map beside the
  spectator;
* `stepRowsR_beside`: a matrix on the rows of the step beside the later words passes through `stepRowsR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Y'' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Y''] [DecidableEq Y''] [Fintype Z] [DecidableEq Z]

/-- **Moving two maps past a word by a unitary passage is moving their product.** -/
theorem ltensorMat_mul_of_unitary (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (g : Matrix (X × Y') (X × Y) ℂ) (h : Matrix (X × Y) (X × Y'') ℂ) :
    ltensorMat c g * ltensorMat c h = ltensorMat c (g * h) := by
  unfold ltensorMat
  have hP := passInMat_mul_adj (Y := Y) c hc
  calc (passInMat c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ g) * passInMat c Y *
        ((passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ h) * passInMat c Y'')
      = (passInMat c Y')ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ g) * (passInMat c Y * (passInMat c Y)ᴴ) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ h) * passInMat c Y'' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, Matrix.mul_one, Matrix.mul_assoc _ ((1 : Matrix Z Z ℂ) ⊗ₖ g), ← mul_kronecker_mul,
          Matrix.one_mul]

/-- **The adjoint of a moved map is the moved adjoint.** -/
theorem ltensorMat_conjTranspose (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) :
    (ltensorMat c g)ᴴ = ltensorMat c gᴴ := by
  unfold ltensorMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, Matrix.mul_assoc]

/-- **A moved map absorbing a Hermitian projection on its source**: if `g E = g` and `Eᴴ = E`, then the moved `E`
fixes the columns of the adjoint of the moved `g`. -/
theorem ltensorMat_absorb_adj (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (g : Matrix (X × Y') (X × Y) ℂ) (E : Matrix (X × Y) (X × Y) ℂ) (hE : Eᴴ = E) (hg : g * E = g) :
    ltensorMat c E * (ltensorMat c g)ᴴ = (ltensorMat c g)ᴴ := by
  have h1 : ltensorMat c g * ltensorMat c E = ltensorMat c g := by
    rw [ltensorMat_mul_of_unitary c hc, hg]
  have h2 := congrArg Matrix.conjTranspose h1
  rw [conjTranspose_mul, ltensorMat_conjTranspose c E, hE] at h2
  exact h2

/-- **A map beside a spectator, moved past a word**, entrywise: the moved map beside the spectator. -/
theorem ltensorMat_rtensorMat_apply (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) (W : Type)
    [Fintype W] [DecidableEq W] (a : X) (z : Z) (y : Y') (w : W) (a' : X) (z' : Z) (y' : Y) (w' : W) :
    ltensorMat c (rtensorMat g W) (a, (z, (y, w))) (a', (z', (y', w'))) =
      ltensorMat c g (a, (z, y)) (a', (z', y')) * (1 : Matrix W W ℂ) w w' := by
  simp only [ltensorMat, passInMat, rtensorMat, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  by_cases hw : w = w'
  · subst hw
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq, hw, Ne.symm hw]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {T Xc Wu Wr C : Type} [Fintype T] [DecidableEq T] [Fintype Xc] [DecidableEq Xc] [Fintype Wu]
  [DecidableEq Wu] [Fintype Wr] [DecidableEq Wr] [Fintype C]

omit [DecidableEq T] in
/-- **A matrix on the rows of the step beside the later words passes through `stepRowsR`.** -/
theorem stepRowsR_beside (D : Matrix (T × (Wu × Xc)) (T × (Wu × Xc)) ℂ)
    (Db : Matrix (T × (Wu × (Xc × Wr))) (T × (Wu × (Xc × Wr))) ℂ)
    (hDb : ∀ a w x wr a' w' x' wr', Db (a, (w, (x, wr))) (a', (w', (x', wr'))) =
      D (a, (w, x)) (a', (w', x')) * (1 : Matrix Wr Wr ℂ) wr wr')
    (M : Matrix (T × (Wu × (Xc × Wr))) C ℂ) :
    stepRowsR (Db * M) = D * stepRowsR M := by
  ext ⟨a, w, x⟩ ⟨wr, c⟩
  simp only [stepRowsR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, hDb, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- The adjoint of a map beside a spectator is the adjoint beside the spectator. -/
theorem rtensorMat_conjTranspose (g : Matrix (X × Y') (X × Y) ℂ) (W : Type) [DecidableEq W] :
    (rtensorMat g W)ᴴ = rtensorMat gᴴ W := by
  ext ⟨a, y, w⟩ ⟨a', y', w'⟩
  simp only [conjTranspose_apply, rtensorMat, Matrix.of_apply, Matrix.one_apply, star_mul', apply_ite star,
    star_one, star_zero]
  by_cases hw : w = w'
  · subst hw; simp
  · simp [hw, Ne.symm hw]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {Rm Rr Zc : Type} [Fintype Rm] [DecidableEq Rm] [Fintype Rr] [DecidableEq Rr] [Fintype Zc] [DecidableEq Zc]

/-- **The absorption of `ltensorMat_absorb_adj`, read through reindexings of the rows** (matrix algebra). -/
theorem ltensorMat_absorb_adj_reix (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (E : Matrix (X × Y) (X × Y) ℂ) (σ : Zc ≃ X × (Z × Y')) (cR : Rr ≃ Zc) (cM : Rm ≃ X × (Z × Y))
    (hA : ltensorMat c E * (ltensorMat c g)ᴴ = (ltensorMat c g)ᴴ) :
    (ltensorMat c E).submatrix cM cM * ((((ltensorMat c g).submatrix σ id).submatrix cR cM)ᴴ) =
      (((ltensorMat c g).submatrix σ id).submatrix cR cM)ᴴ := by
  rw [conjTranspose_submatrix, conjTranspose_submatrix, Matrix.submatrix_submatrix, Function.id_comp,
    Matrix.submatrix_mul_equiv, hA]

/-- **A map beside a spectator, moved past a word and read through reindexings**, entrywise. -/
theorem ltensorMat_rtensorMat_reix_apply (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y) (X × Y) ℂ)
    {Wu Xc Wv : Type} (eU : Wu ≃ Z) (lB : Xc ≃ Y) (eV : Wv ≃ W) (a : X) (w : Wu) (xx : Xc) (wr : Wv) (a' : X)
    (w' : Wu) (xx' : Xc) (wr' : Wv) [DecidableEq Wv] :
    (ltensorMat c (rtensorMat g W)).submatrix ((Equiv.refl X).prodCongr (eU.prodCongr (lB.prodCongr eV)))
        ((Equiv.refl X).prodCongr (eU.prodCongr (lB.prodCongr eV))) (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
      (ltensorMat c g).submatrix ((Equiv.refl X).prodCongr (eU.prodCongr lB))
        ((Equiv.refl X).prodCongr (eU.prodCongr lB)) (a, (w, xx)) (a', (w', xx')) *
        (1 : Matrix Wv Wv ℂ) wr wr' := by
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
  rw [ltensorMat_rtensorMat_apply]
  congr 1
  by_cases hw : wr = wr'
  · subst hw; simp
  · rw [Matrix.one_apply_ne hw, Matrix.one_apply_ne (eV.injective.ne hw)]

end SymPlGH.Evaluation.Odd.Fine
