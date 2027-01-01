module

public import SymPlGH.Paper.Section15NumberingPartialTrace

/-!
# Restricting the list right action to a numbered wire

The frame isometry intertwines the right multiplications and the two
carrier passages. Thus a lift commuting with each list right action
descends to a map commuting with the numbered right action.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {H : Type} [Fintype H] [DecidableEq H] (V : F.Carrier H)

/-- The regular frame isometry carries right multiplication to right multiplication on the lists. -/
theorem chart_list_right_restrict (z : Fin k → ℂ) :
    R.ι * rightMulR (frobRegAlg R) z = rightMulM C.fullMul (R.ι *ᵥ z) * R.ι := by
  change R.ι * rightMulM (C.compMul R.ι) z = _
  rw [R.rightMulM_compMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    rightMulM_commute _ _ R.fullMul_mul_range_kronecker_one, Matrix.mul_assoc,
    Matrix.mul_assoc R.ι, R.iso, Matrix.mul_one]

/-- Restricting the full right action through a carrier gives the numbered right action. -/
theorem chart_list_pass_restrict (z : Fin k → ℂ) :
    (R.ι ⊗ₖ (1 : Matrix H H ℂ)) * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      frameRight C V (R.ι *ᵥ z) * (R.ι ⊗ₖ (1 : Matrix H H ℂ)) := by
  have hp : C.framePass V * (R.ι ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ R.ι) * R.carrierPass V := by
    have h := passCompress_natural_source R.iso (R.framePass_range V) (MatrixPassNatural.one _)
    rw [Matrix.one_mul] at h
    exact h
  have ha : (R.ι ⊗ₖ (1 : Matrix H H ℂ)) * (R.carrierPass V)ᴴ =
      (C.framePass V)ᴴ * ((1 : Matrix H H ℂ) ⊗ₖ R.ι) := by
    have h := passCompress_natural_target R.iso (R.framePass_range V) (MatrixPassNatural.one _)
    rw [Matrix.mul_one] at h
    unfold MatrixPassNatural at h
    have e := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at e
    exact e
  have hm : ((1 : Matrix H H ℂ) ⊗ₖ R.ι) * ((1 : Matrix H H ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) =
      ((1 : Matrix H H ℂ) ⊗ₖ rightMulM C.fullMul (R.ι *ᵥ z)) * ((1 : Matrix H H ℂ) ⊗ₖ R.ι) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, chart_list_right_restrict]
  rw [numberedRightAct_eq_carrierConj R V z]
  unfold frameRight
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.mul_assoc (C.framePass V)ᴴ, hm,
    Matrix.mul_assoc _ (C.framePass V), hp]
  simp only [Matrix.mul_assoc]

/-- A lifted map commuting with the list right actions commutes with the numbered right actions. -/
theorem chart_right_comm_of_lift
    (G : Matrix (Fin k × H) (Fin k × H) ℂ) (M : Matrix (C.frameCode.H × H) (C.frameCode.H × H) ℂ)
    (hi : (R.ι ⊗ₖ (1 : Matrix H H ℂ)) * G = M * (R.ι ⊗ₖ (1 : Matrix H H ℂ)))
    (hr : ∀ z, frameRight C V z * M = M * frameRight C V z) (z : Fin k → ℂ) :
    G * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R V) z * G := by
  have he : (R.ι ⊗ₖ (1 : Matrix H H ℂ)) * (G * numberedRightAct (frobRegAlg R) (frobRefPass R V) z) =
      (R.ι ⊗ₖ (1 : Matrix H H ℂ)) * (numberedRightAct (frobRegAlg R) (frobRefPass R V) z * G) := by
    rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, chart_list_pass_restrict, ← Matrix.mul_assoc, ← hr,
      Matrix.mul_assoc, ← hi, ← Matrix.mul_assoc _ (numberedRightAct _ _ z), chart_list_pass_restrict,
      Matrix.mul_assoc (frameRight C V _) _ G]
  simpa only [iso_cancel (kronOne_iso R.iso H)] using
    congrArg (fun X => (R.ι ⊗ₖ (1 : Matrix H H ℂ))ᴴ * X) he

end SymPlGH.Paper.Section15Steps

