module

public import SymPlGH.Problem.Masked.MaskedFineProductCompression
public import SymPlGH.Core.ProjectionProductCoordinates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The normalized product and unit of the fine host

The coefficient of the two middle projections is the paid
mixed fine passage. Multiplication retains the original
right coordinate of the first basis vector and the left
coordinate of the second.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} {D : MaskedHadamardClassNumbering Hᵀ T}

private theorem sum_classCorners {I F A : Type*} [Fintype I] [Fintype F] [Fintype A]
    (index : I ≃ F × A) (M : I → Matrix I I ℂ) :
    (∑ a : A, ∑ x : F, M (index.symm (x,a))) = ∑ i : I, M i := by
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun xy : F × A => M (index.symm xy))).symm.trans
    (index.symm.sum_comp M)

theorem sum_fineRowCorner (C : MaskedHadamardClassNumbering H S) :
    (∑ a, fineRowCorner C a) = 1 := by
  simp only [fineRowCorner]
  rw [sum_classCorners]
  ext i j
  by_cases same : i = j
  · subst j
    simp only [Matrix.sum_apply, checkerboardRowProjection_apply, and_self,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply_eq]
  · simp [Matrix.sum_apply, checkerboardRowProjection_apply, same,
      show ∀ x : Fin q, ¬ (i = x ∧ j = x) from fun x h => same (h.1.trans h.2.symm)]

theorem sum_fineColumnCorner (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard) :
    (∑ b, fineColumnCorner D b) = 1 := by
  simp only [fineColumnCorner]
  rw [sum_classCorners]
  have total : (∑ y, checkerboardColumnProjection H y) =
      (Fintype.card (Fin q) : ℂ)⁻¹ • (H * Hᴴ) := by
    ext i j
    simp only [Matrix.sum_apply, checkerboardColumnProjection_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  have live : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨D.anchor.val⟩).ne'
  rw [total, hadamard.mul_conjTranspose, smul_smul, inv_mul_cancel₀ live, one_smul]

/-- The ordered matrix basis at the original fine host cut. -/
def fineHostBasis (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T)
    (u : T × S) : Matrix (Fin q) (Fin q) ℂ :=
  fineHostRoot S T • (fineColumnCorner D u.1 * fineRowCorner C u.2)

theorem fineHostBasis_product
    (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)
    (u v : T × S) :
    (fineHostRoot S T)⁻¹ • (fineHostBasis C D u * fineHostBasis C D v) =
      ((doubleFineFourCycle C D).map (starRingEnd ℂ)) (u.1,v.2) (u.2,v.1) •
        fineHostBasis C D (u.1,v.2) := by
  let W := (doubleFineFourCycle C D).map (starRingEnd ℂ)
  let s := fineHostRoot S T
  have nonzero : s ≠ 0 := by
    intro h
    have overlap := fineCorners_trace C D hadamard C.anchor D.anchor
    rw [← fineHostRoot_sq] at overlap
    change (star s * s) * (fineRowCorner C C.anchor * fineColumnCorner D D.anchor).trace = 1 at overlap
    rw [h,mul_zero,zero_mul] at overlap
    exact zero_ne_one overlap
  have charts := (fineHostProductCharts F G hadamard s (fineHostRoot_sq S T)).2.2.2
  have expansion := projectionProductChart_reorder s nonzero (fineRowCorner C) (fineColumnCorner D) W charts
  have product := projectionProductChart_cornerProduct (fineRowCorner C) (fineColumnCorner D) W expansion
    (fun a a' => by
      by_cases h : a = a' <;> simpa [h] using fineRowCorner_mul C a a')
    (fun b b' => by
      by_cases h : b = b' <;> simpa [h] using fineColumnCorner_mul D hadamard b b') u.2 v.2 u.1 v.1
  simp only [fineHostBasis, Matrix.smul_mul, Matrix.mul_smul, product, smul_smul]
  change ((s⁻¹ * (s * (s * W (u.1,v.2) (u.2,v.1)))) : ℂ) • _ =
    (W (u.1,v.2) (u.2,v.1) * s) • _
  congr 1
  rw [← mul_assoc s⁻¹ s, inv_mul_cancel₀ nonzero, one_mul, mul_comm]

theorem fineHostBasis_sum_left (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard) (a : S) :
    (∑ b : T, fineHostBasis C D (b,a)) = fineHostRoot S T • fineRowCorner C a := by
  simp only [fineHostBasis, ← Finset.smul_sum, ← Matrix.sum_mul,
    sum_fineColumnCorner D hadamard, Matrix.one_mul]

theorem fineHostBasis_sum_right (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) (b : T) :
    (∑ a : S, fineHostBasis C D (b,a)) = fineHostRoot S T • fineColumnCorner D b := by
  simp only [fineHostBasis, ← Finset.smul_sum, ← Matrix.mul_sum, sum_fineRowCorner C, Matrix.mul_one]

theorem fineHostBasis_unit (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard) :
    (∑ u, fineHostBasis C D u) = fineHostRoot S T • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  simp only [Fintype.sum_prod_type, fineHostBasis_sum_right, ← Finset.smul_sum, sum_fineColumnCorner D hadamard]

end SymPlGH.TwoSorted
