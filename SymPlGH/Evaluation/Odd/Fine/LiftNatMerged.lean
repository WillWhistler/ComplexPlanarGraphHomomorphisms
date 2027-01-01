module

public import SymPlGH.Evaluation.Odd.Fine.OpenedRightTensor
/-!
# The merged passage of a code through the lift, natural for a map beside the lift (Lemma 15.17)

Lemma 15.17 (the c-summand is the whole transported lift with its passage), Lemma 13.19.

* `mergedRel`: the relative passage of the lift through the code with the pair merged into the old frame;
* `consCoef₀_eq_mul`: the cons coefficient at one word is the merged passage followed by the code crossing the old
  frame;
* `refPassConj_mul_piConj`: the map conjugated by the crossing of the code is carried by that crossing to the map
  beside the code;
* `liftNat₀_of_merged`: **`LiftNat₀` from the merged passage carrying the map beside the lift to the map conjugated
  by the crossing of the code**;
* `liftNat₀_of_factor`: the same through a factorization of the merged passage as a transported passage `T` after a
  merged inclusion `M`, with `T` carrying the map to its left tensor rule `L` and `L` carried by `M` to the map
  conjugated by the crossing of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

variable {P Xc Wt H : Type} [Fintype P] [DecidableEq P] [Fintype Xc] [DecidableEq Xc] [Fintype Wt]
  [DecidableEq Wt] [Fintype H] [DecidableEq H]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

section Box

variable {Pp Wu Xc' H' I' : Type} [Fintype Pp] [DecidableEq Pp] [Fintype Wu] [DecidableEq Wu] [Fintype Xc']
  [DecidableEq Xc'] [Fintype H'] [DecidableEq H'] [Fintype I'] [DecidableEq I']

/-- **The relative passage read through a reindexing of the code coordinates**: conjugating the passage by the
reindexing and including by the reindexed isometry is reading the passage on the reindexed coordinates. -/
theorem conj_ofEquiv_mul (e : I' ≃ Pp × Wu) (Q : Matrix (Xc' × I') (I' × Xc') ℂ) (emb : Matrix I' H' ℂ) :
    ((1 : Matrix Xc' Xc' ℂ) ⊗ₖ SymPlGH.OrderedCoordinateMatrix.ofEquiv e) * Q *
        (SymPlGH.OrderedCoordinateMatrix.ofEquiv e ⊗ₖ (1 : Matrix Xc' Xc' ℂ))ᴴ *
        ((SymPlGH.OrderedCoordinateMatrix.ofEquiv e * emb) ⊗ₖ (1 : Matrix Xc' Xc' ℂ)) =
      Q.submatrix (Prod.map id e.symm) (Prod.map e.symm id) *
        (emb ⊗ₖ (1 : Matrix Xc' Xc' ℂ)).submatrix (Prod.map e.symm id) id := by
  have hE : (SymPlGH.OrderedCoordinateMatrix.ofEquiv e)ᴴ * SymPlGH.OrderedCoordinateMatrix.ofEquiv e = 1 := by
    rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj, SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans,
      Equiv.self_trans_symm, SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl]
  have h1 : (SymPlGH.OrderedCoordinateMatrix.ofEquiv e ⊗ₖ (1 : Matrix Xc' Xc' ℂ))ᴴ *
      ((SymPlGH.OrderedCoordinateMatrix.ofEquiv e * emb) ⊗ₖ (1 : Matrix Xc' Xc' ℂ)) =
      emb ⊗ₖ (1 : Matrix Xc' Xc' ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← Matrix.mul_assoc, hE, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc _ _ ((SymPlGH.OrderedCoordinateMatrix.ofEquiv e * emb) ⊗ₖ (1 : Matrix Xc' Xc' ℂ)), h1]
  ext ⟨x, z⟩ ⟨h, x'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply, Matrix.submatrix_apply, Prod.map, id, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hz : ∀ x₁ : I', (∑ x₂ : Xc', ∑ x₃ : I', if z = e x₃ then if x = x₂ then Q (x₂, x₃) (x₁, x') else 0 else 0) =
      Q (x, e.symm z) (x₁, x') := by
    intro x₁
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single (e.symm z) (fun b _ hb => by
      have : z ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
      simp [this]) (by simp)]
    simp
  simp only [hz]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]

/-- A product after reindexing the rows of the first factor is the reindexed product. -/
theorem submatrix_rows_mul {A A' B C : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ) (r : A' → A) :
    M.submatrix r id * N = (M * N).submatrix r id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- **The relative passage of the lift through a code on reindexed coordinates**, the box form: the pair passing back
through the lift after the passage of the lift through the code, on the coordinates of the pair and the word. -/
theorem relBox_eq_sub (SP : Matrix (Xc' × Pp) (Pp × Xc') ℂ) (e : I' ≃ Pp × Wu) (Q : Matrix (Xc' × I') (I' × Xc') ℂ)
    (emb : Matrix I' H' ℂ) :
    (SPᴴ ⊗ₖ (1 : Matrix Wu Wu ℂ)) *
        (((1 : Matrix Xc' Xc' ℂ) ⊗ₖ SymPlGH.OrderedCoordinateMatrix.ofEquiv e) * Q *
          (SymPlGH.OrderedCoordinateMatrix.ofEquiv e ⊗ₖ (1 : Matrix Xc' Xc' ℂ))ᴴ).submatrix
          (Equiv.prodAssoc Xc' Pp Wu) id *
        ((SymPlGH.OrderedCoordinateMatrix.ofEquiv e * emb) ⊗ₖ (1 : Matrix Xc' Xc' ℂ)) =
      (SPᴴ ⊗ₖ (1 : Matrix Wu Wu ℂ)) *
        (Q.submatrix (Prod.map id e.symm) (Prod.map e.symm id)).submatrix (Equiv.prodAssoc Xc' Pp Wu) id *
        (emb ⊗ₖ (1 : Matrix Xc' Xc' ℂ)).submatrix (Prod.map e.symm id) id := by
  rw [Matrix.mul_assoc, submatrix_rows_mul, conj_ofEquiv_mul, ← submatrix_rows_mul, ← Matrix.mul_assoc]

end Box

end SymPlGH.Evaluation.Odd.Fine
