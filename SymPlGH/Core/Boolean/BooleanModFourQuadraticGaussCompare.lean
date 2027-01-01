module

public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGaussNorm

/-!
# Nonzero sums of Boolean phases with a common polar form

Restricting the complex fourth-root character of a mod-four phase to
an additive subgroup gives the exact quadratic-phase interface. Two
nonzero sums with the same restricted polar form have equal magnitude,
and their squared magnitude is at least the size of that subgroup.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {B : BilinForm (ZMod 2) V} {L : AddSubgroup V}

private theorem modFourComplex_polar (Q : BooleanModFourQuadratic B) (x y : L) :
    groupCopyPolarization L (fun v => fourthPhase Complex.I (Q v.val)) x y =
      booleanSign (K := ℂ) (B x.val y.val) := by
  unfold groupCopyPolarization
  change fourthPhase Complex.I (Q (x.val + y.val)) /
    (fourthPhase Complex.I (Q x.val) * fourthPhase Complex.I (Q y.val)) = _
  rw [Q.character_polar Complex.I Complex.I_sq]
  exact mul_div_cancel_left₀ _ (mul_ne_zero
    (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero))

/-- The complex fourth-root character of a Boolean mod-four
quadratic phase on an additive subgroup. -/
theorem BooleanModFourQuadratic.group_copy_complex_phase (Q : BooleanModFourQuadratic B) :
    GroupCopyQuadraticPhase L (fun v => fourthPhase Complex.I (Q v.val)) where
  at_zero := by
    change fourthPhase Complex.I (Q 0) = 1
    rw [Q.map_zero, fourthPhase_zero]
  norm_one := by
    intro x
    simp [fourthPhase, norm_pow, Complex.norm_I]
  polar_add_left := by
    intro x y z
    simp only [modFourComplex_polar, AddSubgroup.coe_add, map_add, LinearMap.add_apply,
      booleanSign_add]
  polar_add_right := by
    intro x y z
    simp only [modFourComplex_polar, AddSubgroup.coe_add, map_add, booleanSign_add]

omit [Module (ZMod 2) V] in
private theorem groupCopyRadical_eq_of_equalPolarization
    {phase₀ phase₁ : L → ℂ} (q₀ : GroupCopyQuadraticPhase L phase₀)
    (q₁ : GroupCopyQuadraticPhase L phase₁)
    (same : ∀ x y, groupCopyPolarization L phase₀ x y = groupCopyPolarization L phase₁ x y) :
    q₀.radical = q₁.radical := by
  ext x
  simp only [GroupCopyQuadraticPhase.radical, mem_groupQuadraticRadical_iff]
  refine forall_congr' fun y => ?_
  have equal : groupPolar (groupCopyCirclePhase q₀.norm_one) x y =
      groupPolar (groupCopyCirclePhase q₁.norm_one) x y := by
    apply Circle.coe_injective
    simpa only [groupCopyCirclePhase_polar_coe] using same x y
  rw [equal]

/-- A nonzero complete sum is large enough for the signed-defect
comparison. Another phase with the same polar form has either zero
sum or the same magnitude. -/
theorem BooleanModFourQuadratic.complexGauss_lower_and_compare [Fintype L]
    (Q₀ Q₁ : BooleanModFourQuadratic B)
    (nonzero : (∑ x : L, fourthPhase Complex.I (Q₀ x.val)) ≠ 0) :
    (Fintype.card L : ℝ) ≤ ‖∑ x : L, fourthPhase Complex.I (Q₀ x.val)‖ ^ 2 ∧
      ((∑ x : L, fourthPhase Complex.I (Q₁ x.val)) = 0 ∨
        ‖∑ x : L, fourthPhase Complex.I (Q₁ x.val)‖ =
          ‖∑ x : L, fourthPhase Complex.I (Q₀ x.val)‖) := by
  classical
  let q₀ := Q₀.group_copy_complex_phase (L := L)
  let q₁ := Q₁.group_copy_complex_phase (L := L)
  have size₀ := q₀.norm_sq_sum_eq_card_mul_radical_card
    (q₀.sum_ne_zero_iff_radical_phase_one.mp nonzero)
  constructor
  · rw [size₀]
    have positive : 0 < Nat.card q₀.radical := Nat.card_pos
    have one : (1 : ℝ) ≤ Nat.card q₀.radical := by exact_mod_cast Nat.succ_le_of_lt positive
    exact le_mul_of_one_le_right (by positivity) one
  · by_cases zero : (∑ x : L, fourthPhase Complex.I (Q₁ x.val)) = 0
    · exact Or.inl zero
    · right
      have size₁ := q₁.norm_sq_sum_eq_card_mul_radical_card
        (q₁.sum_ne_zero_iff_radical_phase_one.mp zero)
      have radical := groupCopyRadical_eq_of_equalPolarization q₀ q₁ (fun x y => by
        rw [modFourComplex_polar, modFourComplex_polar])
      rw [← radical, ← size₀] at size₁
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact size₁

end

end SymPlGH.Core
