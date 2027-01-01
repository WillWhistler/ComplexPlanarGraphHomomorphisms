module

public import SymPlGH.Core.Finite.FinitePositiveRationalDenominator

/-!
# Tablewise normalization of rational phases

A printed purification value is zero or a positive rational number
times a root of unity. For a finite table, one positive integer clears
all rational denominators and leaves a nonnegative integer times a
root of unity at each entry.
-/

@[expose] public section

namespace SymPlGH

/-- The value is zero or a positive rational times a root of unity. -/
def IsRationalPhaseValue (value : ℂ) : Prop :=
  value = 0 ∨
    ∃ magnitude : ℚ, 0 < magnitude ∧
      ∃ phase : ℂ, IsOfFinOrder phase ∧
        value = (magnitude : ℂ) * phase

/-- The value is a natural number times a root of unity. -/
def IsPureComplexValue (value : ℂ) : Prop :=
  ∃ magnitude : ℕ, ∃ phase : ℂ,
    IsOfFinOrder phase ∧
      value = (magnitude : ℂ) * phase

/-- A finite-order complex phase satisfies a monic polynomial over
`ℚ`. -/
theorem isAlgebraic_of_finiteOrderComplex
    (phase : ℂ) (hphase : IsOfFinOrder phase) :
    IsAlgebraic ℚ phase := by
  obtain ⟨order, horder, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp hphase
  apply isAlgebraic_iff_isIntegral.mpr
  apply IsIntegral.of_pow horder
  rw [hpow]
  exact isIntegral_one

/-- Zero and rational multiples of roots of unity are algebraic
complex numbers. -/
theorem IsRationalPhaseValue.isAlgebraic
    {value : ℂ} (hvalue : IsRationalPhaseValue value) :
    IsAlgebraic ℚ value := by
  rcases hvalue with hzero | ⟨magnitude, _, phase, hphase, heq⟩
  · subst value
    exact isAlgebraic_zero
  · rw [heq, isAlgebraic_iff_isIntegral]
    exact (isAlgebraic_ratCast ℚ magnitude).isIntegral.mul
      (isAlgebraic_of_finiteOrderComplex phase hphase).isIntegral

/-- Finitely many rational phases have a common denominator. -/
theorem finite_rationalPhase_normalization
    {α : Type*} [Fintype α]
    (value : α → ℂ)
    (hrational : ∀ a, IsRationalPhaseValue (value a)) :
    ∃ common : ℕ, 0 < common ∧
      ∀ a, IsPureComplexValue
        ((common : ℂ) * value a) := by
  classical
  have hchoose : ∀ a, ∃ magnitude : ℚ,
      0 < magnitude ∧
        (value a = 0 ∨
          ∃ phase : ℂ, IsOfFinOrder phase ∧
            value a = (magnitude : ℂ) * phase) := by
    intro a
    rcases hrational a with hz |
      ⟨magnitude, hpositive, phase, hphase, hvalue⟩
    · exact ⟨1, one_pos, Or.inl hz⟩
    · exact ⟨magnitude, hpositive,
        Or.inr ⟨phase, hphase, hvalue⟩⟩
  choose magnitude hpositive hcases using hchoose
  obtain ⟨common, hcommon, hinteger⟩ :=
    exists_common_positive_nat_multiple magnitude hpositive
  refine ⟨common, hcommon, ?_⟩
  intro a
  rcases hcases a with hz | ⟨phase, hphase, hvalue⟩
  · exact ⟨0, 1, IsOfFinOrder.one, by simp [hz]⟩
  · obtain ⟨integer, _, hmul⟩ := hinteger a
    refine ⟨integer, phase, hphase, ?_⟩
    have hcast : (common : ℂ) *
        (magnitude a : ℂ) = (integer : ℂ) := by
      exact_mod_cast hmul
    rw [hvalue, ← mul_assoc, hcast]

end SymPlGH
