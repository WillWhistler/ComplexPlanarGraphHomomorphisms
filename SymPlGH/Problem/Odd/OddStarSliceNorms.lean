module

public import SymPlGH.Problem.Odd.OddStarHadamard
public import SymPlGH.Problem.WheelHadamardFixedVector

/-!
# Norms of the slices of a universal star

Each slice is a normalized Hadamard transform of unit entries.
For the middle argument the transform uses the entrywise square,
which remains Hadamard at odd root period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Matrix

private theorem sum_norm_sq_normalized_mulVec {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : M.IsHadamard) (positive : 0 < q) (v : Fin q → ℂ) (unit : ∀ j, ‖v j‖ = 1) :
    (∑ i, ‖(q : ℂ)⁻¹ * (M *ᵥ v) i‖ ^ 2) = 1 := by
  have live : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have transpose : (M.map (starRingEnd ℂ))ᵀ = Mᴴ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def]
  have gram : (M.map (starRingEnd ℂ))ᵀ * M = (q : ℂ) • 1 := by
    rw [transpose]
    simpa only [Fintype.card_fin] using hadamard.conjTranspose_mul
  have entry (j : Fin q) : v j * conj (v j) = 1 := by
    rw [Complex.mul_conj', unit]
    norm_num
  have unscaled : (∑ i, (M *ᵥ v) i * conj ((M *ᵥ v) i)) = (q : ℂ) ^ 2 := by
    rw [SymPlGH.HadamardWheel.sum_mulVec_normSq_of_columnGram (starRingEnd ℂ) M (q : ℂ) gram]
    simp only [entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, pow_two]
  have scaled : (∑ i, ((q : ℂ)⁻¹ * (M *ᵥ v) i) * conj ((q : ℂ)⁻¹ * (M *ᵥ v) i)) = (1 : ℂ) := by
    calc
      _ = ((q : ℂ)⁻¹) ^ 2 * ∑ i, (M *ᵥ v) i * conj ((M *ᵥ v) i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_mul, map_inv₀, map_natCast]
        ring
      _ = _ := by rw [unscaled, ← mul_pow, inv_mul_cancel₀ live, one_pow]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one, Complex.mul_conj'] using scaled

/-- Fixing the first two rows leaves a unit-norm slice in the third row. -/
theorem sum_norm_sq_universalStar_last {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b : Fin q) :
    (∑ c, ‖universalStar H a b c‖ ^ 2) = 1 := by
  let M := H.map (starRingEnd ℂ)
  let v (j : Fin q) := conj (H a j) * H b j ^ 2
  have hM : M.IsHadamard := hadamard.conjTranspose.transpose
  have unit (i j : Fin q) : ‖H i j‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (torsion i j) positive.ne'
  have unitV (j : Fin q) : ‖v j‖ = 1 := by simp [v, norm_pow, unit]
  have value (c : Fin q) : universalStar H a b c = (q : ℂ)⁻¹ * (M *ᵥ v) c := by
    unfold universalStar
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change _ = conj (H c j) * v j
    simp only [v, Complex.star_def]
    ring
  simpa only [value] using sum_norm_sq_normalized_mulVec M hM a.isLt.pos v unitV

/-- At odd period, fixing the two outer arguments leaves a unit-norm
slice in the hub row. -/
theorem sum_norm_sq_universalStar_middle {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) (a c : Fin q) :
    (∑ b, ‖universalStar H a b c‖ ^ 2) = 1 := by
  let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => H i j ^ 2
  let v (j : Fin q) := conj (H a j) * conj (H c j)
  have hM : M.IsHadamard := hadamard_entrywisePower_of_coprime H hadamard a.isLt.pos
    period 2 odd.pos odd.coprime_two_left torsion
  have unit (i j : Fin q) : ‖H i j‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (torsion i j) odd.pos.ne'
  have unitV (j : Fin q) : ‖v j‖ = 1 := by simp [v, unit]
  have value (b : Fin q) : universalStar H a b c = (q : ℂ)⁻¹ * (M *ᵥ v) b := by
    unfold universalStar
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change _ = H b j ^ 2 * v j
    simp only [v, Complex.star_def]
    ring
  simpa only [value] using sum_norm_sq_normalized_mulVec M hM a.isLt.pos v unitV

end SymPlGH.TwoSorted
