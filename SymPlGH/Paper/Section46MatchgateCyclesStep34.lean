module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34Majorana
public import SymPlGH.Paper.Section46MatchgateCyclesStep34Spectrum

/-!
# Lemma 46.7, steps 3 and 4

* Step 3 (`step3_orthogonal`): an invertible `A ∈ 𝒢` acts on the Majorana operators by a complex
  orthogonal matrix: `A γ(v) = γ(Qv) A` with `Qᵀ Q = 1`; the entries of `Q` are
  `Q_{km} = 2^{-l} tr(γ_k A γ_m A⁻¹)` (`step3_entry`).
* Step 4 (`step4_charpoly`, `step4_productForm`): if moreover `Q` has `2l` distinct eigenvalues,
  the eigenvalues of `A` with multiplicities are `c ∏_{i ∈ S} t_i`, `S ⊆ {1, …, l}`, with `c` and
  the `t_i` nonzero (one `t_i` is `-1` when `A` is odd).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset Polynomial
open scoped Kronecker

variable {l : ℕ}

theorem card_finset_fin (l : ℕ) : (Fintype.card (Finset (Fin l)) : ℂ) = 2 ^ l := by
  simp [Fintype.card_finset]

/-- **Step 3.** An invertible `A ∈ 𝒢` satisfies `A γ(v) = γ(Qv) A` for a complex orthogonal `Q`. -/
theorem step3_orthogonal {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) (hU : IsUnit A) :
    ∃ Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ,
      Qᵀ * Q = 1 ∧ ∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hΛ := hA.2
  rw [lambdaOp_eq_majorana] at hΛ
  have hsum : ∑ k, majorana l k ⊗ₖ majorana l k =
      (A ⊗ₖ A) * (∑ k, majorana l k ⊗ₖ majorana l k) * (A⁻¹ ⊗ₖ A⁻¹) := by
    have h2 := congrArg (fun M => (2 : ℂ) • M * (A⁻¹ ⊗ₖ A⁻¹)) hΛ
    simp only [smul_mul_assoc, Matrix.mul_smul, smul_smul] at h2
    norm_num at h2
    rw [← h2, Matrix.mul_assoc, ← mul_kronecker_mul, hAB, one_kronecker_one,
      Matrix.mul_one]
  have hT : ∑ k, (A * majorana l k * A⁻¹) ⊗ₖ (A * majorana l k * A⁻¹) =
      ∑ k, majorana l k ⊗ₖ majorana l k := by
    rw [hsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_kronecker_mul, mul_kronecker_mul]
  obtain ⟨Q, hQ, hQv⟩ := Clifford.orth_of_tensor (isClifford_majorana l) A A⁻¹ hBA hT
  refine ⟨Q, hQ, fun v => ?_⟩
  rw [majoranaOf_eq_cliffordSum, majoranaOf_eq_cliffordSum, ← hQv, Matrix.mul_assoc _ A⁻¹, hBA, Matrix.mul_one]

/-- **Step 3, the entries of `Q`.** `Q_{km} = 2^{-l} tr(γ_k A γ_m A⁻¹)`. -/
theorem step3_entry {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hU : IsUnit A)
    {Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ}
    (hAQ : ∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A) (k m : MajoranaIndex l) :
    Q k m = (2 ^ l : ℂ)⁻¹ * trace (majorana l k * A * majorana l m * A⁻¹) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  rw [← card_finset_fin l]
  exact Clifford.entry_of_intertwine (isClifford_majorana l) A A⁻¹
    (Matrix.mul_nonsing_inv A hdet) Q hAQ k m

/-- **Step 4.** If `A` is invertible, `A γ(v) = γ(Qv) A` with `Qᵀ Q = 1`, and `Q` has `2l`
distinct eigenvalues, then the eigenvalues of `A` with multiplicities are `c ∏_{i ∈ S} t_i`,
`S ⊆ {1, …, l}`, with `c` and the `t_i` nonzero. -/
theorem step4_charpoly {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hU : IsUnit A)
    {Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ} (hQ : Qᵀ * Q = 1)
    (hAQ : ∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A)
    (hQd : Q.charpoly.roots.Nodup) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin l → ℂ, (∀ i, t i ≠ 0) ∧
      A.charpoly = ∏ S : Finset (Fin l), (X - C (c * ∏ i ∈ S, t i)) :=
  Clifford.spectrum_of_orthogonal (isClifford_majorana l) (by simp [mul_comm])
    (by simp [Fintype.card_finset]) A hU Q hQ hAQ hQd

/-- **Step 4**, in the terms of `ProductFormSpectrum`. -/
theorem step4_productForm {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hU : IsUnit A)
    {Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ} (hQ : Qᵀ * Q = 1)
    (hAQ : ∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A)
    (hQd : Q.charpoly.roots.Nodup) : ProductFormSpectrum l A := by
  obtain ⟨c, hc, t, ht, hA⟩ := step4_charpoly hU hQ hAQ hQd
  exact Or.inr ⟨l, le_rfl, c, hc, t, ht, 0, by rw [hA, pow_zero, one_mul]⟩

/-- **Step 4**, with the characteristic polynomial of `Q` separable. -/
theorem step4_productForm_of_separable {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hU : IsUnit A) {Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ} (hQ : Qᵀ * Q = 1)
    (hAQ : ∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A)
    (hQs : Q.charpoly.Separable) : ProductFormSpectrum l A :=
  step4_productForm hU hQ hAQ (Polynomial.nodup_roots hQs)

end SymPlGH.Paper.MatchgateCycles
