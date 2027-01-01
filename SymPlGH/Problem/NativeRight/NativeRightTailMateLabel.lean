module

public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitLabels

/-!
# Name the complementary carry of the original tail

The original complete tail and its return have opposite currents.
The return uses the original last and first source in that order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.RightCarryLabel

variable {period phasePeriod : ℕ}

/-- The bounded label of the opposite carry at the two original
sources, in the reverse direction. -/
def mate (a : RightCarryLabel period phasePeriod) : RightCarryLabel period phasePeriod := by
  let k := a.power.val
  let p := (period-k)%period
  have positive := Nat.zero_lt_of_lt a.power.isLt
  have sum : p+k ≡ 0 [MOD period] := by
    unfold Nat.ModEq
    change ((period-k)%period+k)%period = 0%period
    rw [Nat.mod_add_mod,Nat.sub_add_cancel a.power.isLt.le,Nat.mod_self,Nat.zero_mod]
  have shift := (sum.mul_left 2).add_right a.finish.val.val
  have together : 2*p+(2*k+a.finish.val.val) ≡ a.finish.val.val [MOD period] := by
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.mul_zero,Nat.zero_add] using shift
  refine ⟨(⟨p,Nat.mod_lt _ positive⟩,a.finish,a.start),?_⟩
  exact together.symm.trans (a.property.add_left (2*p)).symm

/-- The mate label starts where the label finishes. -/
@[simp] theorem mate_start (a : RightCarryLabel period phasePeriod) : a.mate.start = a.finish := rfl

/-- The mate label finishes where the label starts. -/
@[simp] theorem mate_finish (a : RightCarryLabel period phasePeriod) : a.mate.finish = a.start := rfl

/-- The power of the mate label is the complementary power. -/
@[simp] theorem mate_power (a : RightCarryLabel period phasePeriod) :
    a.mate.power.val = (period-a.power.val)%period := rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Both original current orders see the sum of a tail and
its named return as zero. -/
theorem mate_currents (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (a : RightCarryLabel period phasePeriod) :
    ((2*a.mate.power.val : ℕ) : R.PortCurrent) = -((2*a.power.val : ℕ) : R.PortCurrent) := by
  let joined : Adjacent period phasePeriod := ⟨(a.mate,a),rfl⟩
  have endPower : (RightCarryLabel.joined joined).power.val = 0 := by
    change ((period-a.power.val)%period+a.power.val)%period = 0
    rw [Nat.mod_add_mod,Nat.sub_add_cancel a.power.isLt.le,Nat.mod_self]
  have both := joined_current (R := R) leftDivides rightDivides joined
  change -((2*(RightCarryLabel.joined joined).power.val : ℕ) : R.PortCurrent) =
    -((2*a.mate.power.val : ℕ) : R.PortCurrent) + -((2*a.power.val : ℕ) : R.PortCurrent) at both
  rw [endPower,Nat.mul_zero,Nat.cast_zero,neg_zero,← neg_add] at both
  exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp both.symm)

end SymPlGH.TwoSorted.RightCarryLabel
