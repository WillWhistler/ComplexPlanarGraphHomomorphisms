module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassCompress

/-!
# Naturality for compressions from naturality on the range (Lemma 13.19)

See Lemma 13.19.

The compression `(1 ⊗ e)ᴴ Q (e ⊗ 1)` along an isometry `e` sees a passage `Q` only on the range `e eᴴ` of the larger
base. So a carrier map is natural for the compression as soon as it is natural for the passage after the cut by the
range on the incoming base (`compressBase_natural_cut`). The same then holds for the passage of a code through a
tensor carrier (`Carrier.tensor_block_comm_of_compress_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {Ω H : Type} [Fintype Ω] [DecidableEq Ω] [Fintype H] [DecidableEq H] (e : Matrix Ω H ℂ)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A carrier map natural for a passage on the range of the isometry is natural for its compression.** -/
theorem compressBase_natural_cut (hiso : eᴴ * e = 1) {AY : Matrix (Y × Ω) (Ω × Y) ℂ}
    {AZ : Matrix (Z × Ω) (Ω × Z) ℂ} {f : Matrix Z Y ℂ}
    (h : AZ * ((1 : Matrix Ω Ω ℂ) ⊗ₖ f) * ((e * eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (f ⊗ₖ (1 : Matrix Ω Ω ℂ)) * AY * ((e * eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    compressBase e AZ * ((1 : Matrix H H ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix H H ℂ)) * compressBase e AY := by
  have hr : ∀ (W : Type) [Fintype W] [DecidableEq W],
      ((e * eᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * (e ⊗ₖ (1 : Matrix W W ℂ)) = e ⊗ₖ (1 : Matrix W W ℂ) := by
    intro W _ _
    rw [← mul_kronecker_mul, Matrix.mul_assoc, hiso, Matrix.mul_one, Matrix.mul_one]
  have h1 : (e ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ f) =
      ((1 : Matrix Ω Ω ℂ) ⊗ₖ f) * (e ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : ((1 : Matrix Z Z ℂ) ⊗ₖ e)ᴴ * (f ⊗ₖ (1 : Matrix Ω Ω ℂ)) =
      (f ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ e)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  unfold compressBase
  calc ((1 : Matrix Z Z ℂ) ⊗ₖ e)ᴴ * AZ * (e ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ f)
      = ((1 : Matrix Z Z ℂ) ⊗ₖ e)ᴴ * (AZ * ((1 : Matrix Ω Ω ℂ) ⊗ₖ f) * ((e * eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (e ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [hr, h1]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ e)ᴴ * (f ⊗ₖ (1 : Matrix Ω Ω ℂ)) * AY * (e ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [h]
        simp only [Matrix.mul_assoc]
        rw [hr]
    _ = _ := by
        rw [h2]
        simp only [Matrix.mul_assoc]

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X : Type} [Fintype X] [DecidableEq X]

/-- **A map of tensor carriers natural on the range for the passages of a larger base is natural for the passage
of the code.** -/
theorem Carrier.tensor_block_comm_of_compress_cut (A : F.Carrier X) (WY : F.Carrier Y) (WZ : F.Carrier Z) (s : σ)
    (e : Matrix Ω (F.code s).H ℂ) (hiso : eᴴ * e = 1) {QA : Matrix (X × Ω) (Ω × X) ℂ}
    {QY : Matrix (Y × Ω) (Ω × Y) ℂ} {QZ : Matrix (Z × Ω) (Ω × Z) ℂ} (hA : A.pass s = compressBase e QA)
    (hY : WY.pass s = compressBase e QY) (hZ : WZ.pass s = compressBase e QZ)
    (rY : MatrixPassNatural QY QY (e * eᴴ)) (rZ : MatrixPassNatural QZ QZ (e * eᴴ))
    (f : Matrix (X × Z) (X × Y) ℂ)
    (hN : successiveCarrierPassage QA QZ * ((1 : Matrix Ω Ω ℂ) ⊗ₖ f) *
        ((e * eᴴ) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (f ⊗ₖ (1 : Matrix Ω Ω ℂ)) * successiveCarrierPassage QA QY *
        ((e * eᴴ) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))) :
    ∀ a c, passageBlock ((A.tensor WZ).pass s) a c * f = f * passageBlock ((A.tensor WY).pass s) a c := by
  rw [Carrier.tensor_pass_compress A WZ s e hiso hA hZ rZ, Carrier.tensor_pass_compress A WY s e hiso hA hY rY]
  exact (matrixCarrierNaturality_iff_block _ _ f).mp (compressBase_natural_cut e hiso hN)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
