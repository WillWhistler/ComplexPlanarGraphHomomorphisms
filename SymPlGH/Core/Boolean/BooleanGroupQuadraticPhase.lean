module

public import SymPlGH.Core.Boolean.BooleanModFourPhaseInjective
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity
public import Mathlib.Algebra.Module.ZMod
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Order.Int.LeastGreatest

/-!
# Boolean mod-four phases and quadratic group-copy phases

On a Boolean vector space, normalized quadratic phases take fourth
roots of unity and their bicharacters take signs. The two descriptions
therefore agree after an additive pullback from a support subgroup.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

/-- A Boolean mod-four phase realizes a quadratic group character on
any additive subgroup of its coordinate space. -/
theorem BooleanModFourQuadratic.group_copy_phase
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : BilinForm (ZMod 2) V} (Q : BooleanModFourQuadratic B)
    (L : AddSubgroup V) :
    GroupCopyQuadraticPhase L (fun x => fourthPhase Complex.I (Q x.val)) := by
  have polar (x y : L) :
      groupCopyPolarization L (fun z => fourthPhase Complex.I (Q z.val)) x y =
        booleanSign (K := ℂ) (B x.val y.val) := by
    unfold groupCopyPolarization
    change fourthPhase Complex.I (Q (x.val + y.val)) /
      (fourthPhase Complex.I (Q x.val) * fourthPhase Complex.I (Q y.val)) = _
    rw [Q.character_polar Complex.I Complex.I_sq]
    apply mul_div_cancel_left₀
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero)
  constructor
  · change fourthPhase Complex.I (Q 0) = 1
    rw [Q.map_zero, fourthPhase_zero]
  · intro x
    simp [fourthPhase, norm_pow]
  · intro x y z
    simp only [polar, AddSubgroup.coe_add, LinearMap.BilinForm.add_left, booleanSign_add]
  · intro x y z
    simp only [polar, AddSubgroup.coe_add, LinearMap.BilinForm.add_right, booleanSign_add]

private theorem booleanDouble_eq_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul]
  rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private theorem complexBooleanSign_injective :
    Function.Injective (booleanSign (K := ℂ)) := by
  intro x y equal
  apply (evenLift_injective : Function.Injective evenLift)
  apply fourthPhase_injective Complex.I Complex.I_sq
  simpa only [fourthPhase_evenLift Complex.I Complex.I_sq] using equal

/-- A quadratic group-copy phase becomes a mod-four quadratic after
pullback to any Boolean vector space. -/
theorem GroupCopyQuadraticPhase.exists_modFourPullback
    {A V : Type*} [AddCommGroup A] [AddCommGroup V] [Module (ZMod 2) V]
    {L : AddSubgroup A} {phase : L → ℂ} (hphase : GroupCopyQuadraticPhase L phase)
    (pullback : V →+ L) :
    ∃ (B : BilinForm (ZMod 2) V) (Q : BooleanModFourQuadratic B),
      ∀ x, phase (pullback x) = fourthPhase Complex.I (Q x) := by
  classical
  let polar (x y : V) := groupCopyPolarization L phase (pullback x) (pullback y)
  have polarLeft (x y z : V) : polar (x + y) z = polar x z * polar y z := by
    simpa only [polar, map_add] using hphase.polar_add_left (pullback x) (pullback y) (pullback z)
  have polarRight (x y z : V) : polar x (y + z) = polar x y * polar x z := by
    simpa only [polar, map_add] using hphase.polar_add_right (pullback x) (pullback y) (pullback z)
  have polarZero (y : V) : polar 0 y = 1 := by
    simp [polar, groupCopyPolarization, hphase.at_zero, hphase.ne_zero]
  let bit (x y : V) : ZMod 2 := if polar x y = 1 then 0 else 1
  have sign (x y : V) : booleanSign (K := ℂ) (bit x y) = polar x y := by
    have square : polar x y * polar x y = 1 := by
      rw [← polarLeft, booleanDouble_eq_zero, polarZero]
    by_cases one : polar x y = 1
    · simp [bit, one, booleanSign]
    · have neg : polar x y = -1 := by
        have factors : (polar x y - 1) * (polar x y + 1) = 0 := by linear_combination square
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp factors).resolve_left (sub_ne_zero.mpr one))
      have bitOne : bit x y = 1 := by simp [bit, one]
      rw [bitOne, neg]
      norm_num [booleanSign]
  let rightLinear (x : V) : V →ₗ[ZMod 2] ZMod 2 :=
    ({ toFun := bit x
       map_zero' := by
         apply complexBooleanSign_injective
         rw [sign]
         simp [polar, groupCopyPolarization, hphase.at_zero, hphase.ne_zero, booleanSign]
       map_add' := by
         intro y z
         apply complexBooleanSign_injective
         change booleanSign (K := ℂ) (bit x (y + z)) = booleanSign (bit x y + bit x z)
         rw [booleanSign_add, sign, sign, sign, polarRight] } : V →+ ZMod 2).toZModLinearMap 2
  let bilinear : BilinForm (ZMod 2) V :=
    ({ toFun := rightLinear
       map_zero' := by
         ext y
         apply complexBooleanSign_injective
         change booleanSign (K := ℂ) (bit 0 y) = booleanSign 0
         rw [sign, polarZero]
         rfl
       map_add' := by
         intro x y
         ext z
         apply complexBooleanSign_injective
         change booleanSign (K := ℂ) (bit (x + y) z) = booleanSign (bit x z + bit y z)
         rw [booleanSign_add, sign, sign, sign, polarLeft] } : V →+ (V →ₗ[ZMod 2] ZMod 2)).toZModLinearMap 2
  have fourth (x : V) : phase (pullback x) ^ 4 = 1 := by
    apply hphase.pow_two_of_nsmul_eq_zero 2
    rw [← map_nsmul, two_nsmul, booleanDouble_eq_zero, map_zero]
  let exponentWitness (x : V) := exists_fourthPhase_of_pow_four_eq_one Complex.I Complex.I_sq
    (phase (pullback x)) (fourth x)
  let exponent (x : V) := Classical.choose (exponentWitness x)
  have realize (x : V) : phase (pullback x) = fourthPhase Complex.I (exponent x) :=
    Classical.choose_spec (exponentWitness x)
  let quadratic : BooleanModFourQuadratic bilinear := {
    toFun := exponent
    polar x y := by
      apply fourthPhase_injective Complex.I Complex.I_sq
      rw [fourthPhase_add _ Complex.I_sq, fourthPhase_add _ Complex.I_sq,
        fourthPhase_evenLift _ Complex.I_sq, ← realize, ← realize, ← realize]
      change phase (pullback (x + y)) =
        phase (pullback x) * phase (pullback y) * booleanSign (bit x y)
      rw [map_add, sign, mul_comm (phase (pullback x) * phase (pullback y))]
      exact (div_mul_cancel₀ _ (mul_ne_zero (hphase.ne_zero _) (hphase.ne_zero _))).symm }
  exact ⟨bilinear, quadratic, realize⟩

end SymPlGH.Core
