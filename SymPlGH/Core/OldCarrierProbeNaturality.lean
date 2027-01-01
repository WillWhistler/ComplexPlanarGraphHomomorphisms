module

public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# The three-strand comparison with either carrier retained

The same two ordered contractions can be read as a comparison
for an old-carrier exchange or as a comparison for the probe
crossing on the physical host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {I O D : Type*} [Fintype I] [Fintype O] [Fintype D]
  [DecidableEq I] [DecidableEq O]

/-- Both readings keep the original ports. In the second one,
the opposite crossing acts on the two probe labels and the
physical host is retained. -/
theorem oldCarrier_slide_iff_probeNatural
    (A : Matrix (I × D) (D × I) ℂ) (W : Matrix (D × O) (O × D) ℂ)
    (S T : Matrix (I × O) (O × I) ℂ) :
    successiveCarrierPassage S W * ((1 : Matrix O O ℂ) ⊗ₖ A) =
      (A ⊗ₖ (1 : Matrix O O ℂ)) * successiveCarrierPassage W T ↔
    MatrixPassNatural (successiveCablePassage S A) (successiveCablePassage A T) W := by
  rw [matrixCarrierNaturality_iff_block, matrixPassNatural_iff_block]
  have left (v u : O) (x y : D) (z i : I) :
      (passageBlock (successiveCarrierPassage S W) v u * A) (z, x) (y, i) =
        (∑ p : O × D, W (x, v) p • passageBlock (successiveCablePassage S A) p (u, y)) z i := by
    rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, successiveCablePassage, passageBlock, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  have right (v u : O) (x y : D) (z i : I) :
      (A * passageBlock (successiveCarrierPassage W T) v u) (z, x) (y, i) =
        (∑ p : D × O, W p (u, y) • passageBlock (successiveCablePassage A T) (x, v) p) z i := by
    rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, successiveCablePassage, passageBlock, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  constructor
  · rintro physical ⟨x, v⟩ ⟨u, y⟩
    ext z i
    rw [← left, ← right, physical v u]
  · intro probe v u
    ext ⟨z, x⟩ ⟨y, i⟩
    rw [left, right, probe (x, v) (u, y)]

end SymPlGH.CopyPartition
