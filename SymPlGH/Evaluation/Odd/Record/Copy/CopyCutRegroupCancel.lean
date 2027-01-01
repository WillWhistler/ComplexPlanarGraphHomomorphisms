module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutRelTail
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCodeTStar

/-!
# The later pairs passing the cell word of the first code undo the regrouping (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `passInMat_mul_ltensorMat`: a map moved past a word by a coisometric passage, after the passage, is the map after
  the passage;
* `passIn_regroup_cancel`: **the later pairs passing the cell word of the first code, after the regrouping step, are
  the plain reordering** of the coordinates of the first code beside those of the later codes (`Sp Spᴴ = 1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section RegroupCancel

variable {P Wt Zr Wr X ZT : Type} [Fintype P] [DecidableEq P] [Fintype Wt] [DecidableEq Wt] [Fintype Zr]
  [DecidableEq Zr] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X] [Fintype ZT] [DecidableEq ZT]

/-- **The later pairs passing the cell word of the first code, after the regrouping step, are the plain reordering**
of the coordinates of the first code beside those of the later codes. -/
theorem passIn_regroup_cancel (c : P × Zr ≃ ZT) (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ) (hSp : Sp * Spᴴ = 1) :
    ((1 : Matrix P P ℂ) ⊗ₖ passInMat Sp (Wr × X)) *
        (regroupStepGen (Wr := Wr) c Sp ⊗ₖ (1 : Matrix X X ℂ)).submatrix
          (fun r : P × (Zr × (Wt × (Wr × X))) => ((c (r.1, r.2.1), (r.2.2.1, r.2.2.2.1)), r.2.2.2.2)) id =
      Matrix.of fun (r : P × (Wt × (Zr × (Wr × X)))) (q : ((P × Wt) × (Zr × Wr)) × X) =>
        if r = (q.1.1.1, (q.1.1.2, (q.1.2.1, (q.1.2.2, q.2)))) then (1 : ℂ) else 0 := by
  ext ⟨p, w, z, wr, x⟩ ⟨⟨⟨p', w'⟩, z', wr'⟩, x'⟩
  have h := congrFun (congrFun hSp (w, z)) (w', z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, id,
    regroupStepGen_apply, passInMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hp : p = p' <;> by_cases hwr : wr = wr' <;> by_cases hx : x = x' <;>
    simp [hp, hwr, hx, ite_and, Finset.sum_ite_eq']
  all_goals
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and] at h
    simp only [← Complex.star_def]
    exact h


/-- The regrouped codes after the later pairs pass the cell word of the first code, beside the old frame: the codes
grouped by code, reordered. -/
theorem passIn_regroup_codes {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] (c : P × Zr ≃ ZT)
    (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ) (hSp : Sp * Spᴴ = 1) (G : Matrix ((P × Wt) × (Zr × Wr)) K ℂ) :
    ((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ passInMat Sp (Wr × X))).submatrix id
        (fun r : (T × ZT) × (Wt × (Wr × X)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) *
      ((((1 : Matrix T T ℂ) ⊗ₖ (regroupStepGen (Wr := Wr) c Sp * G)).submatrix (Equiv.prodAssoc _ _ _) id ⊗ₖ
          (1 : Matrix X X ℂ)).submatrix
        (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id) =
      (((1 : Matrix T T ℂ) ⊗ₖ G) ⊗ₖ (1 : Matrix X X ℂ)).submatrix
        (fun r : T × (P × (Wt × (Zr × (Wr × X)))) => ((r.1, ((r.2.1, r.2.2.1), (r.2.2.2.1, r.2.2.2.2.1))),
          r.2.2.2.2.2)) id := by
  have hA := passIn_regroup_cancel (Wr := Wr) (X := X) c Sp hSp
  let eg : (T × ZT) × (Wt × (Wr × X)) ≃ T × (P × (Zr × (Wt × (Wr × X)))) :=
    ⟨fun r => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2))), fun s => ((s.1, c (s.2.1, s.2.2.1)), s.2.2.2),
      fun r => by simp, fun s => by simp⟩
  have h1 : ((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ passInMat Sp (Wr × X))).submatrix id
      (fun r : (T × ZT) × (Wt × (Wr × X)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) =
      ((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ passInMat Sp (Wr × X))).submatrix id eg := rfl
  rw [h1, star_submatrix_id_mul]
  have h2 : ((((1 : Matrix T T ℂ) ⊗ₖ (regroupStepGen (Wr := Wr) c Sp * G)).submatrix (Equiv.prodAssoc _ _ _) id ⊗ₖ
        (1 : Matrix X X ℂ)).submatrix
      (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id).submatrix eg.symm id =
      ((1 : Matrix T T ℂ) ⊗ₖ (regroupStepGen (Wr := Wr) c Sp ⊗ₖ (1 : Matrix X X ℂ)).submatrix
          (fun r : P × (Zr × (Wt × (Wr × X))) => ((c (r.1, r.2.1), (r.2.2.1, r.2.2.2.1)), r.2.2.2.2)) id) *
        (((1 : Matrix T T ℂ) ⊗ₖ G) ⊗ₖ (1 : Matrix X X ℂ)).submatrix
          (fun s : T × (((P × Wt) × (Zr × Wr)) × X) => ((s.1, s.2.1), s.2.2)) id := by
    ext ⟨a, p, z, w, wr, x⟩ ⟨⟨b, k⟩, x'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, id,
      Matrix.one_apply, Equiv.prodAssoc_apply, eg, Equiv.coe_fn_symm_mk]
    simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum, Finset.sum_mul, mul_comm,
      mul_left_comm, mul_assoc]
  rw [h2, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hA]
  ext ⟨a, p, w, z, wr, x⟩ ⟨⟨b, k⟩, x'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]

end RegroupCancel

end SymPlGH.Evaluation.Odd.Record
