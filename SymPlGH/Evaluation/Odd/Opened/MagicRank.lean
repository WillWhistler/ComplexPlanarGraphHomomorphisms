module

public import SymPlGH.Evaluation.Odd.Structure.MagicBlocks

/-!
# The rank of a magic block (Section 15, one code)

Section 15 (the rank of the point cut), Theorem 15.11.

For a gauged S-form, every magic block `Q_{IJ} = b⁻¹ G^* D_{IJ} G` has trace `|σ|`: the
orthonormality of the `w^λ_{IJ}` (Theorem 15.11) gives `Tr D_{IJ} = |Λ|`, and `G G^* = |σ| 1`
(`trace_Q`). With `trace_doubleCut` of `Opened/Free.lean`, a point cut of the opened carrier has
this rank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.SForm

open Matrix
open scoped BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]
  {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} {F : SForm H} {J₀ : 𝒥}

/-- For a gauged family, each matrix `D I J` has trace equal to the size of `Λ`. -/
theorem trace_D (g : F.Gauged J₀) (I J : 𝒥) : (F.D I J).trace = Fintype.card Λ := by
  simp only [trace, diag, D, ite_true, Fintype.sum_prod_type]
  have each : ∀ l, ∑ A, F.w l I J A * conj (F.w l I J A) = 1 := by
    intro l
    have := inner_w_right g l I J J
    simp only [ite_true] at this
    rw [← this]
    exact Finset.sum_congr rfl fun A _ => mul_comm _ _
  simp [each]

/-- **Section 15, one code.** `Tr Q_{IJ} = |σ|`. -/
theorem trace_Q (g : F.Gauged J₀) [Nonempty Λ] (I J : 𝒥) : (F.Q I J).trace = Fintype.card σ := by
  have hΛ : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Q, trace_smul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, G_mul_conjTranspose g,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_D g, smul_eq_mul, smul_eq_mul]
  field_simp

end SymPlGH.Evaluation.Odd.Structure.SForm
