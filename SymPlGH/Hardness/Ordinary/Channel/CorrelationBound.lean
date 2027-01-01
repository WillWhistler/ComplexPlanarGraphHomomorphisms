module

public import SymPlGH.Problem.OppositeDiamond
public import SymPlGH.Problem.HadamardRestrictedCorrelation

/-!
# The class-sum lower bound for the support of a diamond

Lemma 34.1 and Section 32: if a class `T` of colours has vanishing column
correlations `∑_{a ∈ T} conj H(a,i) H(a,j)` wherever the diamond `Δ(S)(i,j)`
vanishes, then `q ≤ |supp Δ(S)(i,·)| · |T|` (`ambientCard_le_of_correlation`).
The proof is that of the pullback form
(`ambientCard_le_diamondSupportWidth_mul_twinWidth`), stated with the
correlation hypothesis so that it applies whenever the kernel of `S`
annihilates the class sums.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted
open scoped BigOperators Matrix Classical

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The squared modulus of a class correlation of a Hadamard matrix is at most the square of the
    class size. -/
theorem normSq_classCorrelation_le (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (T : Finset C)
    (i j : C) : Complex.normSq (∑ a ∈ T, star (H a i) * H a j) ≤ (T.card : ℝ) * T.card := by
  have unit (a i : C) : ‖H a i‖ = 1 := by
    have eq := Unitary.mul_star_self_of_mem (hadamard.apply_mem a i)
    change H a i * (starRingEnd ℂ) (H a i) = 1 at eq
    rw [Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq] at eq
    nlinarith [norm_nonneg (H a i)]
  have bound : ‖∑ a ∈ T, star (H a i) * H a j‖ ≤ (T.card : ℝ) := calc
    _ ≤ ∑ a ∈ T, ‖star (H a i) * H a j‖ := norm_sum_le _ _
    _ = _ := by
      simp only [norm_mul, norm_star, unit, mul_one, Finset.sum_const, nsmul_one]
  rw [Complex.normSq_eq_norm_sq, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) bound 2

/-- **`q ≤ |supp Δ(S)(i,·)| · |T|`** from vanishing class correlations. -/
theorem ambientCard_le_of_correlation (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (T : Finset C) (live : T.Nonempty) (i : C)
    (correlation : ∀ j, realOppositeDiamond H S i j = 0 →
      ∑ b ∈ T, star (H b i) * H b j = 0) :
    Fintype.card C ≤ Nat.card {j // realOppositeDiamond H S i j ≠ 0} * T.card := by
  let F := Finset.univ.filter fun j => realOppositeDiamond H S i j ≠ 0
  let f (j : C) := Complex.normSq (∑ b ∈ T, star (H b i) * H b j)
  have t_pos : 0 < T.card := Finset.card_pos.mpr live
  have energy : (∑ j, f j) = (Fintype.card C : ℝ) * T.card := by
    simpa only [f, Matrix.conjTranspose_apply, star_star] using
      sum_normSq_restrictedHadamardRowCorrelation Hᴴ hadamard.conjTranspose T i
  have supported : (∑ j ∈ F, f j) = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ outside
    have zero : realOppositeDiamond H S i j = 0 := by
      by_contra differing
      exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, differing⟩)
    unfold f
    rw [correlation j zero, Complex.normSq_zero]
  have bound : (Fintype.card C : ℝ) * T.card ≤ (F.card : ℝ) * T.card * T.card := calc
    _ = ∑ j ∈ F, f j := (supported.trans energy).symm
    _ ≤ ∑ _ ∈ F, (T.card : ℝ) * T.card :=
      Finset.sum_le_sum (fun j _ => normSq_classCorrelation_le H hadamard T i j)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have lower : (Fintype.card C : ℝ) ≤ (F.card : ℝ) * T.card :=
    le_of_mul_le_mul_right bound (by exact_mod_cast t_pos)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast lower

end SymPlGH.Hardness.Ordinary.Channel
