module

public import SymPlGH.Paper.Section14StepsChannelNormal

/-!
# Channels: `𝟙𝟙^*` lies in the range of `Ψ`, and `W 𝟙 = 𝟙` (Section 14.6, Step 4)

* `psi_selfAdjoint`: `Ψ = Φ^*Φ` is self-adjoint for the trace form.
* `psi_fix_of_norm` (the step `Two projections', `𝓑` contains `𝟙𝟙^*`): at finite type, a matrix whose norm `Φ`
  keeps is fixed by `Ψ`; in particular `Ψ(𝟙𝟙^*) = 𝟙𝟙^*` when `Φ(𝟙𝟙^*) = 𝟙𝟙^*` (`psi_ones`).
* `exists_unitary_fixOne` (the step `A conjugation', `we may take W 𝟙 = 𝟙`): if a unitary `W` satisfies
  `W 𝟙𝟙^* W^* = 𝟙𝟙^*`, a unitary multiple `W'` of it has `W' 𝟙 = 𝟙` and the same conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannel

open Matrix
open scoped ComplexOrder ComplexConjugate

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ)

theorem psi_selfAdjoint (X Y : Matrix ι ι ℂ) : trace (Xᴴ * psi G Y) = trace ((psi G X)ᴴ * Y) := by
  have h1 : trace (Xᴴ * psi G Y) = trace ((kraus G X)ᴴ * kraus G Y) := by rw [psi, trace_kraus_adj]
  have h2 : trace ((psi G X)ᴴ * Y) = star (trace (Yᴴ * psi G X)) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h3 : trace (Yᴴ * psi G X) = trace ((kraus G Y)ᴴ * kraus G X) := by rw [psi, trace_kraus_adj]
  rw [h1, h2, h3, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- **A matrix whose norm `Φ` keeps is fixed by `Ψ`**, at finite type. -/
theorem psi_fix_of_norm (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (X : Matrix ι ι ℂ)
    (h : trace ((kraus G X)ᴴ * kraus G X) = trace (Xᴴ * X)) : psi G X = X := by
  have a : trace (Xᴴ * psi G X) = trace (Xᴴ * X) := by rw [psi, ← trace_kraus_adj, h]
  have b : trace ((psi G X)ᴴ * X) = trace (Xᴴ * X) := by rw [← psi_selfAdjoint, a]
  have c : trace ((psi G X)ᴴ * psi G X) = trace (Xᴴ * X) := by
    rw [← psi_selfAdjoint, psi_idem G tp unital finite, a]
  have z : trace ((X - psi G X)ᴴ * (X - psi G X)) = 0 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, a, b,
      c]
    ring
  exact (sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp z)).symm

/-- The all-ones matrix `𝟙𝟙^*`. -/
def ones : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

/-- **`Ψ(𝟙𝟙^*) = 𝟙𝟙^*`** when the channel fixes `𝟙𝟙^*`. -/
theorem psi_ones (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (h : kraus G ones = ones) :
    psi G ones = ones :=
  psi_fix_of_norm G tp unital finite ones (by rw [h])

/-- **We may take `W 𝟙 = 𝟙`**: a unitary with `W 𝟙𝟙^* W^* = 𝟙𝟙^*` has a unitary multiple `W'` with `W' 𝟙 = 𝟙`
and `W' X W'^* = W X W^*` for every `X`. -/
theorem exists_unitary_fixOne {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (hJ : W * ones * Wᴴ = ones) :
    ∃ W' : Matrix ι ι ℂ, W' * W'ᴴ = 1 ∧ W' *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      ∀ X, W' * X * W'ᴴ = W * X * Wᴴ := by
  by_cases hι : IsEmpty ι
  · exact ⟨W, hU, Subsingleton.elim _ _, fun _ => rfl⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨x0⟩ := hι
  set v : ι → ℂ := fun _ => 1 with hv
  set n : ℂ := (Fintype.card ι : ℂ)
  have hn : n ≠ 0 := by
    have : Nonempty ι := ⟨x0⟩
    simp only [n, ne_eq, Nat.cast_eq_zero]
    exact Fintype.card_ne_zero
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have comm : W * ones = ones * W := by
    have := congrArg (· * W) hJ
    simp only [Matrix.mul_assoc, WW, Matrix.mul_one] at this
    exact this
  have onesu : ∀ u : ι → ℂ, ones *ᵥ u = (∑ b, u b) • v := by
    intro u; funext a; simp [ones, mulVec, dotProduct, v]
  set lam : ℂ := n⁻¹ * ∑ b, (W *ᵥ v) b
  have Wv : W *ᵥ v = lam • v := by
    have h := congrArg (· *ᵥ v) comm
    simp only [← mulVec_mulVec] at h
    rw [onesu v, onesu (W *ᵥ v), mulVec_smul] at h
    have hsum : (∑ _b : ι, v _b) = n := by simp [v, n]
    rw [hsum] at h
    calc W *ᵥ v = n⁻¹ • (n • W *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
      _ = lam • v := by rw [h, smul_smul]
  have normv : star v ⬝ᵥ v = n := by simp [v, n, dotProduct]
  have norm' : star lam * lam = 1 := by
    have e : star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec, WW, one_mulVec]
    rw [Wv, star_smul, smul_dotProduct, dotProduct_smul, normv, smul_eq_mul, smul_eq_mul] at e
    have e' : (star lam * lam) * n = 1 * n := by rw [mul_assoc, e, one_mul]
    exact mul_right_cancel₀ hn e'
  have norm : lam * star lam = 1 := by rw [mul_comm]; exact norm'
  refine ⟨star lam • W, ?_, ?_, fun X => ?_⟩
  · rw [conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul, norm', one_smul]
  · rw [smul_mulVec, Wv, smul_smul, norm', one_smul]
  · rw [conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      norm', one_smul]

end SymPlGH.Paper.StepsChannel
