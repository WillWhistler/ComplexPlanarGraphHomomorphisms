module

public import SymPlGH.Core.Finite.FiniteGroupCopyDerivativeGramCriterion
public import SymPlGH.Core.Finite.FiniteGroupQuadraticRadicalQuotient

/-!
# Radical reduction for the group-copy quadratic phase

The group-copy terminal predicate uses complex unit-modulus phases,
whereas the radical algebra uses the circle group. These checked
conversions transfer exact cancellation and quotient factorization
to the phase appearing in the group-copy Holant sum.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- A subgroup of a finite group is finite. -/
noncomputable local instance radicalFintype [Fintype L]
    (R : AddSubgroup L) : Fintype R := Fintype.ofFinite _

/-- A quotient of a finite group is finite. -/
noncomputable local instance radicalQuotientFintype [Fintype L]
    (R : AddSubgroup L) : Fintype (L ⧸ R) := Fintype.ofFinite _

/-- The circle-valued form of a quadratic phase is one at zero. -/
theorem GroupCopyQuadraticPhase.circle_at_zero
    (hphase : GroupCopyQuadraticPhase L phase) :
    groupCopyCirclePhase hphase.norm_one 0 = 1 := by
  apply Circle.coe_injective
  simpa using hphase.at_zero

/-- The polar form of the circle-valued phase is multiplicative in the first argument. -/
theorem GroupCopyQuadraticPhase.circle_polar_left
    (hphase : GroupCopyQuadraticPhase L phase) :
    ∀ x y z,
      groupPolar (groupCopyCirclePhase hphase.norm_one) (x + y) z =
        groupPolar (groupCopyCirclePhase hphase.norm_one) x z *
          groupPolar (groupCopyCirclePhase hphase.norm_one) y z := by
  intro x y z
  apply Circle.coe_injective
  simpa only [groupCopyCirclePhase_polar_coe, Circle.coe_mul] using
    hphase.polar_add_left x y z

/-- The polar form of the circle-valued phase is multiplicative in the second argument. -/
theorem GroupCopyQuadraticPhase.circle_polar_right
    (hphase : GroupCopyQuadraticPhase L phase) :
    ∀ x y z,
      groupPolar (groupCopyCirclePhase hphase.norm_one) x (y + z) =
        groupPolar (groupCopyCirclePhase hphase.norm_one) x y *
          groupPolar (groupCopyCirclePhase hphase.norm_one) x z := by
  intro x y z
  apply Circle.coe_injective
  simpa only [groupCopyCirclePhase_polar_coe, Circle.coe_mul] using
    hphase.polar_add_right x y z

/-- The exact radical of the circle-valued version of a group-copy
terminal phase. -/
noncomputable def GroupCopyQuadraticPhase.radical
    (hphase : GroupCopyQuadraticPhase L phase) : AddSubgroup L :=
  groupQuadraticRadical (groupCopyCirclePhase hphase.norm_one)
    hphase.circle_at_zero hphase.circle_polar_left

/-- A nontrivial radical phase cancels the entire exact complex sum. -/
theorem GroupCopyQuadraticPhase.sum_zero_of_radical_phase_ne_one
    [Fintype L]
    (hphase : GroupCopyQuadraticPhase L phase)
    {r : L} (hr : r ∈ hphase.radical)
    (hrphase : phase r ≠ 1) :
    (∑ x : L, phase x) = 0 := by
  have hne : groupCopyCirclePhase hphase.norm_one r ≠ 1 := by
    intro h
    apply hrphase
    have hc := congrArg (fun z : Circle => (z : ℂ)) h
    simpa using hc
  simpa only [groupCopyCirclePhase_coe] using
    (groupQuadraticSum_zero_of_radical_phase_ne_one
      (groupCopyCirclePhase hphase.norm_one)
      hphase.circle_at_zero hphase.circle_polar_left hr hne)

/-- If the radical phase is trivial, the group-copy sum is its
radical cardinality times an exact nondegenerate quotient sum. -/
theorem GroupCopyQuadraticPhase.sum_eq_radical_card_mul_quotient
    [Fintype L]
    (hphase : GroupCopyQuadraticPhase L phase)
    (htrivial : ∀ r ∈ hphase.radical, phase r = 1) :
    ∃ qbar : L ⧸ hphase.radical → Circle,
      (∀ x : L,
        qbar ((QuotientAddGroup.mk' hphase.radical) x) =
          groupCopyCirclePhase hphase.norm_one x) ∧
      (∑ x : L, phase x) =
        (Nat.card hphase.radical : ℂ) *
          ∑ c, (qbar c : ℂ) := by
  have htrivialCircle :
      ∀ r ∈ hphase.radical,
        groupCopyCirclePhase hphase.norm_one r = 1 := by
    intro r hr
    apply Circle.coe_injective
    simpa using htrivial r hr
  obtain ⟨qbar, hdesc, hsum⟩ :=
    groupQuadraticSum_eq_radical_card_mul_quotient
      (groupCopyCirclePhase hphase.norm_one)
      hphase.circle_at_zero hphase.circle_polar_left
      htrivialCircle
  have hsum' := hsum
  rw [← Nat.card_eq_fintype_card] at hsum'
  exact ⟨qbar, hdesc, by
    convert hsum' using 1 <;>
      simp only [GroupCopyQuadraticPhase.radical,
        groupCopyCirclePhase_coe]
    congr 1⟩

end SymPlGH.Core
