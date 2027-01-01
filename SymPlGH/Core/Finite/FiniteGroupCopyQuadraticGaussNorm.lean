module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge
public import SymPlGH.Core.Finite.FiniteGroupQuadraticGaussNorm

/-!
# Exact magnitude and nonvanishing of group-copy quadratic sums

This transfers the circle-valued Gauss-sum identity to the complex
phase interface used by the one-sort group-copy terminal theorem.
It remains a semantic statement; no costed decomposition is asserted.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- Trivial radical character gives the exact squared magnitude of
the complete quadratic sum. -/
theorem GroupCopyQuadraticPhase.norm_sq_sum_eq_card_mul_radical_card
    [Fintype L]
    (hphase : GroupCopyQuadraticPhase L phase)
    (htrivial : ∀ r ∈ hphase.radical, phase r = 1) :
    ‖∑ x : L, phase x‖ ^ 2 =
      (Fintype.card L : ℝ) * (Nat.card hphase.radical : ℝ) := by
  have htrivialCircle :
      ∀ r ∈ hphase.radical,
        groupCopyCirclePhase hphase.norm_one r = 1 := by
    intro r hr
    apply Circle.coe_injective
    simpa using htrivial r hr
  have h := groupQuadraticGauss_norm_sq_eq_card_mul_radical_card
    (groupCopyCirclePhase hphase.norm_one)
    hphase.circle_at_zero hphase.circle_polar_left htrivialCircle
  simpa only [groupCopyCirclePhase_coe, GroupCopyQuadraticPhase.radical,
    Nat.card_eq_fintype_card] using h

/-- The complete finite quadratic sum is nonzero precisely when its
radical character is trivial. -/
theorem GroupCopyQuadraticPhase.sum_ne_zero_iff_radical_phase_one
    [Fintype L]
    (hphase : GroupCopyQuadraticPhase L phase) :
    (∑ x : L, phase x) ≠ 0 ↔
      ∀ r ∈ hphase.radical, phase r = 1 := by
  constructor
  · intro hsum r hr
    by_contra hne
    exact hsum (hphase.sum_zero_of_radical_phase_ne_one hr hne)
  · intro htrivial
    have htrivialCircle :
        ∀ r ∈ hphase.radical,
          groupCopyCirclePhase hphase.norm_one r = 1 := by
      intro r hr
      apply Circle.coe_injective
      simpa using htrivial r hr
    simpa only [groupCopyCirclePhase_coe] using
      (groupQuadraticGauss_ne_zero_of_radical_phase_one
        (groupCopyCirclePhase hphase.norm_one)
        hphase.circle_at_zero hphase.circle_polar_left htrivialCircle)

end SymPlGH.Core
