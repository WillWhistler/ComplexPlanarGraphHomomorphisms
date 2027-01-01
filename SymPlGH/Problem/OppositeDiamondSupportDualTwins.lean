module

public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Problem.Native.NativeNeutralUniformWidths

/-!
# Twin relation of an opposite diamond

A chord with equivalence classes as its positive support gives
the corresponding dual classes on the diamond's equal rows.
The diagonal deficit gives both directions of the exact read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix Classical

variable {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
private theorem star_diamondColumnPhase (H : Matrix C C ℂ) (i j a : C) :
    star (diamondColumnPhase H i j a) = diamondColumnPhase H j i a := by
  simp only [diamondColumnPhase, star_mul, star_star]

/-- The chord's support relation is read by the equal rows of its
opposite diamond in the dual Hadamard partition. -/
theorem oppositeDiamond_sameRow_iff_dualSupport
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (psd : S.PosSemidef) (nonnegative : ∀ a b, 0 ≤ S a b)
    (classes : Setoid C) (support : ∀ a b, S a b ≠ 0 ↔ classes.r a b) (i j : C) :
    realOppositeDiamond H S i = realOppositeDiamond H S j ↔
      (hadamardColumnDual H hadamard classes).r i j := by
  constructor
  · intro equal a b related
    have live := (nonnegative a b).lt_of_ne ((support a b).mpr related).symm
    have phase := diamondColumnPhase_eq_of_twinRows H hadamard S nonnegative i j a b equal live
    simpa only [star_diamondColumnPhase] using congrArg star phase
  · intro related
    let D := realOppositeDiamond H S
    have deficit : D i i - D i j = 0 := by
      rw [show D i i - D i j = _ from realOppositeDiamond_diagonal_sub_entry H hadamard S i j]
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      by_cases live : S a b = 0
      · rw [live, zero_mul, zero_div]
      · have phase := related a b ((support a b).mp live)
        have eq : diamondColumnPhase H i j a = diamondColumnPhase H i j b := by
          simpa only [star_diamondColumnPhase] using congrArg star phase
        rw [eq, sub_self, Complex.normSq_zero, mul_zero, zero_div]
    have dPS := realOppositeDiamond_posSemidef H S psd nonnegative
    have dDiag (a : C) : D a a = ∑ x, ∑ y, S x y := realOppositeDiamond_diagonal H S hadamard a
    exact (posSemidef_entry_eq_diagonal_iff_row D dPS _ dDiag i j).mp
      ((sub_eq_zero.mp deficit).symm.trans (dDiag i))

end SymPlGH.TwoSorted
