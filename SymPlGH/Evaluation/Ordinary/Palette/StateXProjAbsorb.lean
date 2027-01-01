module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSource

/-!
# The read projection of an odd strand is absorbed by the edge and the actions

Lemmas 17.7, 17.9 and 17.20 and Theorem 17.23: the edge `U = j (S/s) j*` and the two actions of the strand on
an odd strand are maps of the range of the read projection `P_X = j j*`: `P_X U = U` (`edgeProj_route`), the right
action through the split absorbs `P_X ⊗ 1` (`rightActProj_route`) and the left action absorbs `1 ⊗ P_X`
(`leftActProj_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- The range projection of an isometric chart is idempotent. -/
theorem chart_proj_idem {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- When the factors `T` are identities, the projected edge expression for an isometric chart `J`
    is `J * V * Jᴴ`. -/
theorem edgeProj_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) (V : Matrix (Fin n) (Fin n) ℂ)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1)
    (h₃ : T₃ = 1) :
    T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃) * (J * V * Jᴴ) = J * V * Jᴴ := by
  subst h₀ h₁ h₂ h₃
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [chart_proj_idem _ hJ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- The host form of the right action after the read projection. -/
theorem rightActProj_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (T₄ : Matrix (Fin n) (Fin n) ℂ) (h₀ : T₀ = 1)
    (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) (h₄ : T₄ = 1) :
    ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
        ((T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃)) ⊗ₖ T₄) =
      ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ := by
  subst h₀ h₁ h₂ h₃ h₄
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [chart_proj_idem _ hJ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
    ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, Matrix.mul_one]

/-- The host form of the left action after the read projection. -/
theorem leftActProj_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (T₄ : Matrix (Fin n) (Fin n) ℂ) (h₀ : T₀ = 1)
    (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) (h₄ : T₄ = 1) :
    J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
        (T₄ ⊗ₖ (T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃))) =
      J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ := by
  subst h₀ h₁ h₂ h₃ h₄
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [chart_proj_idem _ hJ, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]

/-- **The edge is followed by the read projection without change**: `P_X U = U`. -/
theorem edgeProj_route (o : Bool) :
    (statePalette P words).read' (.comp (edgeDiagS P words o) (projDiagX P words o)) =
      (statePalette P words).read' (edgeDiagS P words o) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_edgeDiagS, projDiagX, stateExp_read'_gen, stateRange_tensor,
    stateRange_even, stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact edgeProj_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri) _ _ _ _ (by spread_one)
    (by spread_one) (by spread_one) (by spread_one)

/-- **The right action through the split absorbs the read projection of its odd input.** -/
theorem rightActProj_route (o : Bool) :
    (statePalette P words).read' (.comp (.tensor (projDiagX P words o) (.id αA)) (.adjoint (splitDiagS P words o))) =
      (statePalette P words).read' (.adjoint (splitDiagS P words o)) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_splitDiagS, projDiagX, stateExp_read'_gen, stateRange_tensor, stateRange_odd, stateRange_even,
    pairOpenG_val', pairCloseG_val']
  exact rightActProj_host (oddChartOf P o) (oddChartOf_iso P o) _ _ _ _ _ (by spread_one) (by spread_one)
    (by spread_one) (by spread_one) (by spread_one)

/-- **The left action absorbs the read projection of its odd input.** -/
theorem leftActProj_route (o : Bool) :
    (statePalette P words).read' (.comp (.tensor (.id αA) (projDiagX P words o)) (leftActDiag P words o)) =
      (statePalette P words).read' (leftActDiag P words o) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_leftActDiag, projDiagX,
    stateExp_read'_gen, stateRange_tensor, stateRange_odd, stateRange_even, pairOpenG_val', pairCloseG_val']
  exact leftActProj_host (oddChartOf P o) (oddChartOf_iso P o) _ _ _ _ _ (by spread_one) (by spread_one)
    (by spread_one) (by spread_one) (by spread_one)

end SymPlGH.Evaluation.Ordinary.Palette
