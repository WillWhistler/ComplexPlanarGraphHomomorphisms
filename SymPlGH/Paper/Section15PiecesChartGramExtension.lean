module

public import SymPlGH.Paper.Section15PiecesChartGramNaturality

/-!
# A full-list extension of the closed Gram
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
variable {U V Y : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype Y] [DecidableEq Y]

omit [DecidableEq V] in
/-- The extension equations give a rectangular intertwiner. -/
theorem chart_gram_extension_map (ι : Matrix V U ℂ) (hi : ιᴴ * ι = 1)
    (F : Matrix (V × Y) (V × Y) ℂ) (G : Matrix (U × Y) (U × Y) ℂ)
    (he : F * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F)
    (hc : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F =
      (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * G * (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) :
    (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * G = F * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have h := congrArg (· * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) (he.trans hc)
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hi, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc _ (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hi, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.mul_one] at h
  exact h.symm

/-- Passing to the chart Gram preserves the full-list extension. -/
theorem chart_gram_extension {H : Type} [Fintype H] [DecidableEq H] (B : Matrix Y (H × Y) ℂ)
    (ι : Matrix V U ℂ) (hi : ιᴴ * ι = 1)
    (F : Matrix (V × Y) (V × Y) ℂ) (G : Matrix (U × Y) (U × Y) ℂ)
    (he : F * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F)
    (hc : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F =
      (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * G * (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) :
    let S := chartClosedGram B F
    let T := chartClosedGram B G
    (ι ⊗ₖ (1 : Matrix H H ℂ)) * T = S * (ι ⊗ₖ (1 : Matrix H H ℂ)) ∧
    S * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * S ∧
    ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * S =
      (ι ⊗ₖ (1 : Matrix H H ℂ)) * T * (ι ⊗ₖ (1 : Matrix H H ℂ))ᴴ := by
  have h := chartClosedGram_intertwine B ι G F (chart_gram_extension_map ι hi F G he hc)
  have k := chartClosedGram_intertwine B (ι * ιᴴ) F F he.symm
  refine ⟨h, k.symm, ?_⟩
  rw [k, h, Matrix.mul_assoc (chartClosedGram B F), Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
end SymPlGH.Paper.Section15Steps

