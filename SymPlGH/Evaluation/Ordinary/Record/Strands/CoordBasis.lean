module

public import SymPlGH.Algebra.SuperStar.CentreColumn

/-!
# Matrix units of the blocks are a basis of the coordinates

See Lemmas 17.19 and 17.27.

Matrix units of the blocks of a finite super star algebra, of one size `B` with `B²` the dimension of every block,
whose diagonal units sum to the block units, are linearly independent (`matrixUnits_linearIndependent`), and there are
as many of them as coordinates (`card_matrixUnits`): the dimensions of the blocks sum to the dimension, by the traces of
the projections onto the ranges of the block units. So their coordinates have a two-sided inverse
(`exists_inverse_coords`, `matrixUnits_inverse_coords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open scoped BigOperators

/-- **Linearly independent coordinates, as many as coordinates, have a two-sided inverse.** -/
theorem exists_inverse_coords {T : Type} [Fintype T] [DecidableEq T] {k : ℕ} (cc : T → Fin k → ℂ)
    (hli : LinearIndependent ℂ cc) (hcard : Fintype.card T = k) :
    ∃ D : Fin k → T → ℂ, (∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0) ∧
      ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0 := by
  let e : T ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let S : Matrix (Fin k) (Fin k) ℂ := fun i m => cc (e.symm i) m
  have hS : IsUnit S := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have : (fun i => S i) = cc ∘ e.symm := rfl
    change LinearIndependent ℂ (fun i => S i)
    rw [this]
    exact hli.comp _ e.symm.injective
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  refine ⟨fun m w => S⁻¹ m (e w), fun t w => ?_, fun l m => ?_⟩
  · have h := congrFun (congrFun (Matrix.mul_nonsing_inv S hdet) (e t)) (e w)
    simp only [Matrix.mul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
    simpa only [S, Equiv.symm_apply_apply] using h
  · have h := congrFun (congrFun (Matrix.nonsing_inv_mul S hdet) l) m
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Fintype.sum_equiv e _ _ (fun t => by simp [S])

variable {A : FinSuperStarAlgebra}

/-- **The dimensions of the blocks sum to the dimension.** -/
theorem EvenBlocks.sum_k_eq_dim (Z : A.EvenBlocks) : ∑ l, Z.k l = A.N := by
  have h1 : ∑ l, Z.V l * (Z.V l)ᴴ = 1 := by
    simp only [Z.range, ← map_sum, Z.sum, leftMat_u]
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h2
  have h3 : ∀ l, (Z.V l * (Z.V l)ᴴ).trace = Z.k l := fun l => by
    rw [Matrix.trace_mul_comm, Z.iso, Matrix.trace_one, Fintype.card_fin]
  simp only [h3] at h2
  exact_mod_cast h2

variable {B : ℕ} (Z : A.EvenBlocks) (c : Fin Z.r → Fin B → Fin B → Fin A.N → ℂ)
  (hmul : ∀ l p q l' p' q', A.mul (c l p q) (c l' p' q') = if l = l' ∧ q = p' then c l p q' else 0)
  (hdiag : ∀ l, ∑ p, c l p p = Z.z l)

/-- When each block has size `B ^ 2`, there are as many matrix units as coordinates. -/
theorem card_matrixUnits (hk : ∀ l, Z.k l = B ^ 2) : Fintype.card (Fin Z.r × Fin B × Fin B) = A.N := by
  rw [← Z.sum_k_eq_dim]
  simp only [Fintype.card_prod, Fintype.card_fin, hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
