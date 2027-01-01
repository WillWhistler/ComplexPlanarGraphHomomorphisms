module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Core.MixedMatrixWord

/-!
# The later relative passage moved past the cell word of the first code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time), Lemma 13.19 (the passage through a
word is the successive passage through its letters).

* `regroupStepGen`, `regroupStepGen_apply`: the regrouping step of `t :: ts` for a regrouping of the pairs, and its
  entries;
* `ltensorMat_pass_apply`: the entries of a map moved past a word by a passage;
* `relTail_ltensor` (matrix algebra): **the second factor of the relative passage through `t :: ts`
  (`listRelPass_cons`), after the later pairs pass back through the cell word of `t`, is the relative passage through
  `ts` moved past the cell word of `t` by the later pairs**, beside the first pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)

section RelTail

variable {P Wt Zr Wr X ZT : Type} [Fintype P] [DecidableEq P] [Fintype Wt] [DecidableEq Wt] [Fintype Zr]
  [DecidableEq Zr] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X] [Fintype ZT] [DecidableEq ZT]

/-- **The regrouping step** for a regrouping `c` of the pairs: the pair of the first code, then the later pairs
passed back through the cell word of the first code (`Spᴴ`). -/
def regroupStepGen (c : P × Zr ≃ ZT) (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ) :
    Matrix (ZT × (Wt × Wr)) ((P × Wt) × (Zr × Wr)) ℂ :=
  ofEquiv (((Equiv.refl P).prodCongr (Equiv.prodAssoc Zr Wt Wr)).trans
      ((Equiv.prodAssoc P Zr (Wt × Wr)).symm.trans (c.prodCongr (Equiv.refl (Wt × Wr))))) *
    ((1 : Matrix P P ℂ) ⊗ₖ (Spᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ))) *
    ofEquiv ((Equiv.prodAssoc P Wt (Zr × Wr)).trans ((Equiv.refl P).prodCongr (Equiv.prodAssoc Wt Zr Wr).symm))

/-- The entries of the regrouping step. -/
theorem regroupStepGen_apply (c : P × Zr ≃ ZT) (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ) (p0 : P) (z0 : Zr) (w2 : Wt)
    (wr2 : Wr)
    (p' : P) (w' : Wt) (z' : Zr) (wr' : Wr) :
    regroupStepGen (Wr := Wr) c Sp (c (p0, z0), (w2, wr2)) ((p', w'), (z', wr')) =
      if p0 = p' ∧ wr2 = wr' then star (Sp (w', z') (z0, w2)) else 0 := by
  unfold regroupStepGen
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, ofEquiv_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  simp [Fintype.sum_prod_type, Equiv.prodAssoc, Equiv.prodCongr_apply, ite_and]

/-- The entries of a map moved past a word by a passage. -/
theorem ltensorMat_pass_apply (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ) (O' : Matrix (Zr × (X × Wr)) (Zr × (Wr × X)) ℂ)
    (z : Zr) (w : Wt) (y : X × Wr) (z0 : Zr) (w2 : Wt) (y2 : Wr × X) :
    ltensorMat Sp O' (z, (w, y)) (z0, (w2, y2)) =
      ∑ w' : Wt, ∑ z' : Zr, ∑ z'' : Zr, star (Sp (w', z') (z, w)) * O' (z', y) (z'', y2) * Sp (w', z'') (z0, w2) := by
  obtain ⟨x0, wr0⟩ := y
  simp [ltensorMat, passInMat, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_mul, mul_assoc, apply_ite (starRingEnd ℂ), ite_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The later relative passage after the regrouping step is the later passage moved past the cell word of the first
code by the later pairs** (Lemma 13.19): `Πᴴ ((1 ⊗ O) (rg ⊗ 1)ᴴ) = 1_P ⊗ ltensorMat Sp O` on the regrouped columns, with
`Π = 1_P ⊗ passInMat Sp`. -/
theorem relTail_ltensor (c : P × Zr ≃ ZT) (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ)
    (O : Matrix ((Zr × X) × Wr) ((Zr × Wr) × X) ℂ) :
    (((1 : Matrix P P ℂ) ⊗ₖ passInMat Sp (X × Wr)).submatrix
        (fun r : (P × Wt) × ((Zr × X) × Wr) => (r.1.1, (r.1.2, (r.2.1.1, (r.2.1.2, r.2.2))))) id)ᴴ *
      (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ O).submatrix id (Equiv.prodAssoc (P × Wt) (Zr × Wr) X) *
        (regroupStepGen (Wr := Wr) c Sp ⊗ₖ (1 : Matrix X X ℂ))ᴴ) =
    ((1 : Matrix P P ℂ) ⊗ₖ ltensorMat Sp (O.submatrix (Equiv.prodAssoc Zr X Wr).symm
        (Equiv.prodAssoc Zr Wr X).symm)).submatrix id
      (fun q : (ZT × (Wt × Wr)) × X => ((c.symm q.1.1).1, ((c.symm q.1.1).2, (q.1.2.1, (q.1.2.2, q.2))))) := by
  ext ⟨p, z, w, x, wr⟩ ⟨⟨zt, w2, wr2⟩, x2⟩
  obtain ⟨⟨p0, z0⟩, rfl⟩ := c.surjective zt
  rw [Matrix.submatrix_apply, kroneckerMap_apply, id, Equiv.symm_apply_apply, ltensorMat_pass_apply]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, kroneckerMap_apply, id,
    Fintype.sum_prod_type, regroupStepGen_apply, passInMat, Matrix.of_apply, Matrix.one_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply]
  simp only [apply_ite star, star_zero, star_star, Prod.mk.injEq, mul_ite, ite_mul, one_mul,
    mul_one, zero_mul, mul_zero, ite_and, Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hp : p = p0
  · subst hp
    simp only [ite_true, mul_assoc]
  · simp [hp, Ne.symm hp]

end RelTail

end SymPlGH.Evaluation.Odd.Record
