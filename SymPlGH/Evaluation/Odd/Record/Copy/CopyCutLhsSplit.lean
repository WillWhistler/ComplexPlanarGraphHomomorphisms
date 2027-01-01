module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutTailMatch
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCodeTStar

/-!
# The left side of the step of the star form split at the code part (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `lsplit_kron`, `lsplit_merge`: a product beside the old frame and the merge beside the lift and the words, regrouped;
* `lhsSplit_algebra` (matrix algebra): **the merge after the relative passage through `t :: ts` on `V` is the merge of
  all the pairs after the code part `N` after the later passage moved past the cell word of `t`**, when the relative
  passage is `N` after `1_P ⊗ M` (`listRelPass_cons` with `relTail_ltensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section LhsSplit

variable {T P Zr ZT Wt Wr X C K : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype ZT] [DecidableEq ZT] [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr]
  [Fintype X] [DecidableEq X] [Fintype C] [Fintype K] [DecidableEq K]

/-- A product beside the old frame, read on the relative coordinates. -/
theorem lsplit_kron (N : Matrix ((ZT × X) × (Wt × Wr)) K ℂ) (L : Matrix K ((ZT × (Wt × Wr)) × X) ℂ) :
    ((1 : Matrix T T ℂ) ⊗ₖ (N * L)).submatrix
        (fun r : ((T × ZT) × X) × (Wt × Wr) => (r.1.1.1, ((r.1.1.2, r.1.2), r.2)))
        (fun q : ((T × ZT) × (Wt × Wr)) × X => (q.1.1.1, ((q.1.1.2, q.1.2), q.2))) =
      ((1 : Matrix T T ℂ) ⊗ₖ N).submatrix
          (fun r : ((T × ZT) × X) × (Wt × Wr) => (r.1.1.1, ((r.1.1.2, r.1.2), r.2))) id *
        ((1 : Matrix T T ℂ) ⊗ₖ L).submatrix id
          (fun q : ((T × ZT) × (Wt × Wr)) × X => (q.1.1.1, ((q.1.1.2, q.1.2), q.2))) := by
  rw [show (1 : Matrix T T ℂ) ⊗ₖ (N * L) = ((1 : Matrix T T ℂ) ⊗ₖ N) * ((1 : Matrix T T ℂ) ⊗ₖ L) by
    rw [← mul_kronecker_mul, Matrix.one_mul]]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]

/-- The merge beside the lift and the words, regrouped: the merge beside the words of the first code, the lift and
the later words. -/
theorem lsplit_merge (m : Matrix (T × ZT) T ℂ) :
    (((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)).submatrix
        (Equiv.prodAssoc T X (Wt × Wr)).symm id).submatrix
        (fun r : T × (Wt × (X × Wr)) => (r.1, (r.2.2.1, (r.2.1, r.2.2.2)))) id =
      (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)).submatrix id
        (fun r : ((T × ZT) × X) × (Wt × Wr) => (r.1.1, (r.2.1, (r.1.2, r.2.2)))) := by
  ext ⟨a, w, x, wr⟩ ⟨⟨⟨b, f⟩, x'⟩, w', wr'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, id,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : w = w' <;> by_cases h3 : wr = wr' <;> simp [h1, h2, h3]

/-- **The left side of the step at `t :: ts` split at the code part** (matrix algebra): with the relative passage
`Rel = N ((1_P ⊗ M) on τ)` (`listRelPass_cons`, `relTail_ltensor`), the merge after `1 ⊗ Rel` on `V` is the merge of
all the pairs after `1 ⊗ N` (the code part, read on the coordinates of the merge) after `1 ⊗ (1_P ⊗ M)` on `V′`. -/
theorem lhsSplit_algebra (c : P × Zr ≃ ZT) (m : Matrix (T × ZT) T ℂ)
    (N : Matrix ((ZT × X) × (Wt × Wr)) (P × (Zr × (Wt × (X × Wr)))) ℂ)
    (M : Matrix (Zr × (Wt × (X × Wr))) (Zr × (Wt × (Wr × X))) ℂ)
    (Rel : Matrix ((ZT × X) × (Wt × Wr)) ((ZT × (Wt × Wr)) × X) ℂ) (V : Matrix (((T × ZT) × (Wt × Wr)) × X) C ℂ)
    (hRel : Rel = N * ((1 : Matrix P P ℂ) ⊗ₖ M).submatrix id
      (fun q : (ZT × (Wt × Wr)) × X => ((c.symm q.1.1).1, ((c.symm q.1.1).2, (q.1.2.1, (q.1.2.2, q.2)))))) :
    (((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)).submatrix
        (Equiv.prodAssoc T X (Wt × Wr)).symm id *
      ((1 : Matrix T T ℂ) ⊗ₖ Rel).submatrix
        (fun r : ((T × ZT) × X) × (Wt × Wr) => (r.1.1.1, ((r.1.1.2, r.1.2), r.2)))
        (fun q : ((T × ZT) × (Wt × Wr)) × X => (q.1.1.1, ((q.1.1.2, q.1.2), q.2))) * V).submatrix
        (fun r : T × (Wt × (X × Wr)) => (r.1, (r.2.2.1, (r.2.1, r.2.2.2)))) id =
      (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) *
        (((1 : Matrix T T ℂ) ⊗ₖ N).submatrix
            (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((r.1.2, r.2.2.1), (r.2.1, r.2.2.2))))
            (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) *
          (((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ M)).submatrix
              (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2))))
              (fun r : (T × ZT) × (Wt × (Wr × X)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) *
            V.submatrix (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id)) := by
  subst hRel
  let e₁ : ((T × ZT) × X) × (Wt × Wr) ≃ (T × ZT) × (Wt × (X × Wr)) :=
    ⟨fun r => (r.1.1, (r.2.1, (r.1.2, r.2.2))), fun r => ((r.1, r.2.2.1), (r.2.1, r.2.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let cfE : (T × ZT) × (Wt × (X × Wr)) ≃ T × (P × (Zr × (Wt × (X × Wr)))) :=
    ⟨fun r => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2))),
      fun r => ((r.1, c (r.2.1, r.2.2.1)), r.2.2.2),
      fun r => by simp, fun r => by simp⟩
  let eV : (T × ZT) × (Wt × (Wr × X)) ≃ ((T × ZT) × (Wt × Wr)) × X :=
    ⟨fun r => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2), fun r => (r.1.1, (r.1.2.1, (r.1.2.2, r.2))),
      fun _ => rfl, fun _ => rfl⟩
  have hA := lsplit_kron (T := T) N (((1 : Matrix P P ℂ) ⊗ₖ M).submatrix id
      (fun q : (ZT × (Wt × Wr)) × X => ((c.symm q.1.1).1, ((c.symm q.1.1).2, (q.1.2.1, (q.1.2.2, q.2))))))
  have hM := lsplit_merge (T := T) (X := X) (Wt := Wt) (Wr := Wr) m
  have hsub : ∀ {A B Cc D : Type} [Fintype B] (M : Matrix A B ℂ) (f : D → A) (N : Matrix B Cc ℂ),
      (M * N).submatrix f id = M.submatrix f id * N := by
    intro A B Cc D _ M f N
    ext i j
    simp [Matrix.mul_apply]
  have hL : ((1 : Matrix T T ℂ) ⊗ₖ (((1 : Matrix P P ℂ) ⊗ₖ M).submatrix id
      (fun q : (ZT × (Wt × Wr)) × X => ((c.symm q.1.1).1, ((c.symm q.1.1).2, (q.1.2.1, (q.1.2.2, q.2))))))).submatrix
        id (fun q : ((T × ZT) × (Wt × Wr)) × X => (q.1.1.1, ((q.1.1.2, q.1.2), q.2))) * V =
      ((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ M)).submatrix id
          (fun r : (T × ZT) × (Wt × (Wr × X)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) *
        V.submatrix (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id := by
    rw [show V.submatrix (fun r : (T × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id =
      V.submatrix ⇑eV.symm.symm id from rfl, ← star_submatrix_id_mul]
    congr 1
  rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hL, hsub, hM]
  rw [show (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)).submatrix id
      (fun r : ((T × ZT) × X) × (Wt × Wr) => (r.1.1, (r.2.1, (r.1.2, r.2.2)))) =
      (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)).submatrix id ⇑e₁ from rfl,
    star_submatrix_id_mul]
  congr 1
  rw [show ((1 : Matrix T T ℂ) ⊗ₖ N).submatrix
      (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((r.1.2, r.2.2.1), (r.2.1, r.2.2.2))))
      (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) =
      (((1 : Matrix T T ℂ) ⊗ₖ N).submatrix
        (fun r : (T × ZT) × (Wt × (X × Wr)) => (r.1.1, ((r.1.2, r.2.2.1), (r.2.1, r.2.2.2)))) id).submatrix id
        ⇑cfE from rfl, star_submatrix_id_mul, hsub]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [cfE]

end LhsSplit

end SymPlGH.Evaluation.Odd.Record
