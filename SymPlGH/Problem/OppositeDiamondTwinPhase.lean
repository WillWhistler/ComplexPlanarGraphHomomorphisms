module

public import SymPlGH.Problem.OppositeDiamond

/-!
# Phases read by a twin row of the opposite diamond

The difference between the diamond diagonal and an off-diagonal
entry is a weighted sum of squared differences of unit phases.
Equal diamond rows therefore force the two column ratios to agree
at the endpoints of every positive chord entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The column ratio at a single centre colour, for unit entries. -/
def diamondColumnPhase (H : Matrix C C ℂ) (i j a : C) : ℂ :=
  H a i * star (H a j)

private theorem normSq_entry (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (a i : C) :
    Complex.normSq (H a i) = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, Complex.ofReal_one]
  exact Unitary.mul_star_self_of_mem (hadamard.apply_mem a i)

/-- The diamond column phase has squared norm one. -/
theorem normSq_diamondColumnPhase (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (i j a : C) :
    Complex.normSq (diamondColumnPhase H i j a) = 1 := by
  rw [diamondColumnPhase, Complex.normSq_mul]
  change Complex.normSq (H a i) * Complex.normSq ((starRingEnd ℂ) (H a j)) = 1
  rw [Complex.normSq_conj, normSq_entry H hadamard, normSq_entry H hadamard, one_mul]

/-- The diagonal deficit is exactly a weighted sum of squared distances. -/
theorem realOppositeDiamond_diagonal_sub_entry (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (i j : C) :
    realOppositeDiamond H S i i - realOppositeDiamond H S i j =
      ∑ a, ∑ b, S a b * Complex.normSq (diamondColumnPhase H i j a - diamondColumnPhase H i j b) / 2 := by
  rw [realOppositeDiamond_diagonal H S hadamard i]
  simp only [realOppositeDiamond, oppositeDiamond_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have factor :
      (S a b : ℂ) * (H a i * star (H b i)) * star (H a j * star (H b j)) =
        (S a b : ℂ) * (diamondColumnPhase H i j a * star (diamondColumnPhase H i j b)) := by
    simp only [diamondColumnPhase, star_mul, star_star]
    ring
  rw [factor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.normSq_sub, normSq_diamondColumnPhase H hadamard,
    normSq_diamondColumnPhase H hadamard]
  change _ = S a b * (1 + 1 - 2 * (diamondColumnPhase H i j a * star (diamondColumnPhase H i j b)).re) / 2
  ring

/-- A live original entry forces equality of the column phases for
two rows that are twins in the opposite diamond. -/
theorem diamondColumnPhase_eq_of_twinRows (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (nonnegative : ∀ a b, 0 ≤ S a b) (i j a b : C)
    (twins : realOppositeDiamond H S i = realOppositeDiamond H S j)
    (live : 0 < S a b) : diamondColumnPhase H i j a = diamondColumnPhase H i j b := by
  have diag : realOppositeDiamond H S i i = realOppositeDiamond H S i j :=
    (realOppositeDiamond_diagonal H S hadamard i).trans
      ((realOppositeDiamond_diagonal H S hadamard j).symm.trans (congrFun twins j).symm)
  let w (x y : C) := S x y * Complex.normSq (diamondColumnPhase H i j x - diamondColumnPhase H i j y) / 2
  have sums : ∑ x, ∑ y, w x y = 0 := by
    rw [← realOppositeDiamond_diagonal_sub_entry H hadamard S i j, diag, sub_self]
  have nn (x y : C) : 0 ≤ w x y :=
    div_nonneg (mul_nonneg (nonnegative x y) (Complex.normSq_nonneg _)) (by norm_num)
  have outer := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun x : C => ∑ y, w x y) (fun x _ => Finset.sum_nonneg (fun y _ => nn x y))).mp
      sums a (Finset.mem_univ a)
  have term := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun y : C => w a y) (fun y _ => nn a y)).mp outer b (Finset.mem_univ b)
  have zero : Complex.normSq (diamondColumnPhase H i j a - diamondColumnPhase H i j b) = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp term).resolve_right (by norm_num))).resolve_left live.ne'
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp zero)

end SymPlGH.TwoSorted
