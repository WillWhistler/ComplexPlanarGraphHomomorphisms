module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport

/-! The Gram assertion of Lemmas 15.17(b) and 15.69 in an arbitrary orthonormal basis. -/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes

variable {H Y ι : Type} [Fintype H] [Fintype Y] [Fintype ι]

/-- The matrix of a change of label basis acts on the right of the family columns. -/
theorem famGram_rebasis (F : H → Matrix Y Y ℂ) (U : Matrix H ι ℂ) :
    famGram (fun t => ∑ z, U z t • F z) = Uᴴ * famGram F * U := by
  classical
  have he : famGramCols (fun t => ∑ z, U z t • F z) = famGramCols F * U := by
    ext ab t
    simp only [famGramCols, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [famGram_eq, he, famGram_eq, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The factor is unchanged for all orthonormal bases, even for Parseval systems. -/
theorem famGram_rebasis_projection [DecidableEq H] {F : H → Matrix Y Y ℂ} {d : ℂ}
    (hg : ∃ P, IsOrthProjection P ∧ famGram F = d • P)
    (U : Matrix H ι ℂ) (hU : U * Uᴴ = 1) :
    ∃ Q, IsOrthProjection Q ∧ famGram (fun t => ∑ z, U z t • F z) = d • Q := by
  obtain ⟨P, hp, hg⟩ := hg
  refine ⟨Uᴴ * P * U, ⟨?_, ?_⟩, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ (P * U), hU, Matrix.one_mul, ← Matrix.mul_assoc P P U, hp.idempotent]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hp.hermitian, Matrix.mul_assoc]
  · rw [famGram_rebasis, hg, Matrix.mul_smul, Matrix.smul_mul]

end SymPlGH.Paper.Section15Steps
