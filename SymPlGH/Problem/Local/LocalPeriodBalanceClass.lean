module

public import SymPlGH.Problem.Local.LocalPeriodBalanced

/-!
# Balance classes for periodic residue completion

The class records the difference of the two signed demand totals
modulo the gcd of the reduced shore orders. It is read from the
encoded marked graph and vanishes exactly when a connected input
with both shores can be completed by full-period edge bundles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r}

/-- The modulus of the period balance class. -/
def ResiduePalette.periodBalanceModulus (R : ResiduePalette P) (period : ℕ) : ℕ :=
  (reducedShoreOrder R.leftOrder period).gcd (reducedShoreOrder R.rightOrder period)

/-- The period balance modulus of residue palette is positive. -/
theorem ResiduePalette.periodBalanceModulus_pos (R : ResiduePalette P) (period : ℕ) :
    0 < R.periodBalanceModulus period :=
  Nat.gcd_pos_of_pos_left _ (reducedShoreOrder_pos R.leftOrder period R.leftPositive)

/-- The period balance class of an input. -/
def FieldedInput.periodBalanceClass (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) : ZMod (R.periodBalanceModulus period) :=
  ((∑ v, input.leftPeriodDemand R period v) - (∑ v, input.rightPeriodDemand R period v) : ℤ)

/-- The period balance class vanishes exactly when the input is balanced. -/
theorem FieldedInput.periodBalanceClass_eq_zero_iff (input : FieldedInput P)
    (R : ResiduePalette P) (period : ℕ) :
    input.periodBalanceClass R period = 0 ↔
      ShoreDemandsCompatible (reducedShoreOrder R.leftOrder period)
        (reducedShoreOrder R.rightOrder period)
        (input.leftPeriodDemand R period) (input.rightPeriodDemand R period) := by
  unfold FieldedInput.periodBalanceClass ShoreDemandsCompatible
  rw [← Int.cast_zero (R := ZMod (R.periodBalanceModulus period)),
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [zero_sub, Int.dvd_neg, ResiduePalette.periodBalanceModulus]

abbrev DemandWords := listBitEncoding intBitEncoding

/-- Compute the canonical representative of the balance class by
summing the signed demand words and taking a fixed-modulus remainder. -/
def periodBalanceClassProgram (R : ResiduePalette P) (period : ℕ) :
    Program (FieldedInput P) ℕ (fieldedInputBits P) natBitEncoding := by
  let modulus := R.periodBalanceModulus period
  have hnz : (modulus : ℤ) ≠ 0 := by
    exact_mod_cast (R.periodBalanceModulus_pos period).ne'
  let words := (projectSecond graphNumericEncoding (prodBitEncoding DemandWords DemandWords)).comp
    (periodBundleDemandsProgram R period)
  let left := integerListSum.comp (projectFirst DemandWords DemandWords)
  let right := integerListSum.comp (projectSecond DemandWords DemandWords)
  let delta := integerSubtraction.comp ((left.fanout right).comp words)
  let division := (fixedIntegerDivModProgram modulus hnz).comp delta
  exact integerToNatural.comp ((projectSecond intBitEncoding intBitEncoding).comp division)

/-- The program computes the value of the input's period balance class. -/
@[simp] theorem periodBalanceClassProgram_run (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) :
    (periodBalanceClassProgram R period).run input = (input.periodBalanceClass R period).val := by
  let : NeZero (R.periodBalanceModulus period) := ⟨(R.periodBalanceModulus_pos period).ne'⟩
  let words := (projectSecond graphNumericEncoding (prodBitEncoding DemandWords DemandWords)).comp
    (periodBundleDemandsProgram R period)
  have read : words.run input =
      (List.ofFn (input.leftPeriodDemand R period), List.ofFn (input.rightPeriodDemand R period)) := by
    change ((periodBundleDemandsProgram R period).run input).2 = _
    rw [periodBundleDemandsProgram_run]
    rfl
  simp only [periodBalanceClassProgram, Program.comp_run, Program.fanout_run, projectSecond_run,
    projectFirst_run, fixedIntegerDivModProgram_run, integerToNatural_run, integerSubtraction_run,
    integerListSum_run]
  change (((words.run input).1.sum - (words.run input).2.sum) %
    (R.periodBalanceModulus period : ℤ)).toNat = (input.periodBalanceClass R period).val
  rw [read, List.sum_ofFn, List.sum_ofFn, FieldedInput.periodBalanceClass]
  simpa only [Int.toNat_natCast] using (congrArg Int.toNat
    (ZMod.val_intCast (n := R.periodBalanceModulus period)
      ((∑ v, input.leftPeriodDemand R period v) - (∑ v, input.rightPeriodDemand R period v)))).symm

end SymPlGH.TwoSorted
