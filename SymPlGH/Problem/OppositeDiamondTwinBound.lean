module

public import SymPlGH.Problem.OppositeDiamondTwinPhase
public import SymPlGH.Problem.HadamardRestrictedCorrelation

/-!
# Twin width of an opposite diamond

At every twin of the chosen diamond row, the same nonzero chord
pair gives the same unit phase. Restricting the Hadamard correlation
to these twins, each occupied chord entry contributes the squared
size of the twin class to the total energy.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix Classical

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The number of occupied entries in one chord row times the
number of twins of any diamond row is at most the ambient size. -/
theorem supportWidth_mul_diamondTwinWidth_le
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (nonnegative : ∀ a b, 0 ≤ S a b) (a i : C) :
    Nat.card {b // S a b ≠ 0} * Nat.card {j // realOppositeDiamond H S i = realOppositeDiamond H S j} ≤
      Fintype.card C := by
  let F := Finset.univ.filter fun b => S a b ≠ 0
  let T := Finset.univ.filter fun j => realOppositeDiamond H S i = realOppositeDiamond H S j
  have t_pos : 0 < T.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let u (b j : C) := H a j * star (H b j)
  have constant (b : C) (hb : b ∈ F) (j : C) (hj : j ∈ T) : u b j = u b i := by
    have occupied : S a b ≠ 0 := (Finset.mem_filter.mp hb).2
    have live : 0 < S a b := (nonnegative a b).lt_of_ne occupied.symm
    have twins : realOppositeDiamond H S i = realOppositeDiamond H S j := (Finset.mem_filter.mp hj).2
    have phase := diamondColumnPhase_eq_of_twinRows H hadamard S nonnegative i j a b twins live
    change H a i * star (H a j) = H b i * star (H b j) at phase
    have ub := Unitary.mul_star_self_of_mem (hadamard.apply_mem b i)
    have ua := Unitary.mul_star_self_of_mem (hadamard.apply_mem a j)
    calc
      H a j * star (H b j) = H a j * ((H b i * star (H b i)) * star (H b j)) := by rw [ub, one_mul]
      _ = H a j * (H b i * star (H b j)) * star (H b i) := by ring
      _ = (H a j * star (H a j)) * (H a i * star (H b i)) := by rw [← phase]; ring
      _ = H a i * star (H b i) := by rw [ua, one_mul]
  have energy (b : C) (hb : b ∈ F) : Complex.normSq (∑ j ∈ T, u b j) = (T.card : ℝ) * T.card := by
    have sum : ∑ j ∈ T, u b j = (T.card : ℂ) * u b i := by
      rw [Finset.sum_congr rfl (constant b hb)]
      simp only [Finset.sum_const, nsmul_eq_mul]
    rw [sum, Complex.normSq_mul, Complex.normSq_natCast]
    have unitValue : Complex.normSq (u b i) = 1 :=
      normSq_diamondColumnPhase Hᵀ hadamard.transpose a b i
    rw [unitValue, mul_one]
  have bound : (F.card : ℝ) * T.card * T.card ≤ (Fintype.card C : ℝ) * T.card := calc
    _ = ∑ b ∈ F, Complex.normSq (∑ j ∈ T, u b j) := by
      rw [Finset.sum_congr rfl energy]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ b, Complex.normSq (∑ j ∈ T, u b j) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Complex.normSq_nonneg _)
    _ = _ := sum_normSq_restrictedHadamardRowCorrelation H hadamard T a
  have upper : (F.card : ℝ) * T.card ≤ Fintype.card C :=
    le_of_mul_le_mul_right bound (by exact_mod_cast t_pos)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast upper

end SymPlGH.TwoSorted
