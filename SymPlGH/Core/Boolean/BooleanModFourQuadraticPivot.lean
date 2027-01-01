module

public import SymPlGH.Core.Boolean.BooleanFullPhasePivot
public import Mathlib.Tactic.Ring

/-!
# A full mod-four quadratic-phase invariant at one pivot

The polar form of a Boolean `ℤ/4ℤ` phase is twice a Boolean bilinear
form. That form can have nonzero diagonal when unary coefficients are
odd. This module gives the precise invariant and proves the local
residual-basis unary formula under the support hypotheses actually
needed by the costed coefficient producer.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

/-- One Boolean field element viewed as a mod-four zero-or-one value. -/
def z4OfF2 (value : ZMod 2) : ZMod 4 :=
  (value.val : ZMod 4)

/-- The even mod-four image of one Boolean field element. -/
def evenLift (value : ZMod 2) : ZMod 4 :=
  2 * z4OfF2 value

/-- The lift of `0` is `0`. -/
@[simp] theorem z4OfF2_zero : z4OfF2 0 = 0 := rfl
/-- The lift of `1` is `1`. -/
@[simp] theorem z4OfF2_one : z4OfF2 1 = 1 := rfl
/-- The even lift of `0` is `0`. -/
@[simp] theorem evenLift_zero : evenLift 0 = 0 := rfl
/-- The even lift of `1` is `2`. -/
@[simp] theorem evenLift_one : evenLift 1 = 2 := rfl

/-- The even lift from `ZMod 2` to `ZMod 4` is additive. -/
theorem evenLift_add (left right : ZMod 2) :
    evenLift (left + right) =
      evenLift left + evenLift right := by
  fin_cases left <;> fin_cases right <;> decide

/-- The lift from `ZMod 2` to `ZMod 4` is multiplicative. -/
theorem z4OfF2_mul (left right : ZMod 2) :
    z4OfF2 (left * right) =
      z4OfF2 left * z4OfF2 right := by
  fin_cases left <;> fin_cases right <;> decide

/-- The mod-four phase has an even Boolean bilinear polar form.
No alternation or symmetry assumption is hidden in the structure. -/
structure BooleanModFourQuadratic
    {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    (C : BilinForm (ZMod 2) V) where
  toFun : V → ZMod 4
  polar : ∀ x y,
    toFun (x + y) =
      toFun x + toFun y + evenLift (C x y)

instance {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {C : BilinForm (ZMod 2) V} :
    CoeFun (BooleanModFourQuadratic C)
      (fun _ => V → ZMod 4) :=
  ⟨BooleanModFourQuadratic.toFun⟩

namespace BooleanModFourQuadratic

variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}

/-- A mod-four quadratic phase vanishes at zero. -/
theorem map_zero
    (phase : BooleanModFourQuadratic C) :
    phase 0 = 0 := by
  have h := phase.polar 0 0
  simpa using h

/-- A mod-four quadratic phase is homogeneous for Boolean scalars. -/
theorem map_smul
    (phase : BooleanModFourQuadratic C)
    (a : ZMod 2) (x : V) :
    phase (a • x) = z4OfF2 a * phase x := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · left; rfl
    · right; rfl
  rcases ha with rfl | rfl
  · simpa using phase.map_zero
  · simp

/-- The total unary coefficient on a residual basis vector. The
additional hypotheses state that the odd-phase diagonal polar form
does not couple this original basis vector to either pivot and does
not couple the two pivots. They hold for distinct coordinate vectors
with a diagonal odd-phase polar form. -/
theorem residual_unary
    (phase : BooleanModFourQuadratic C)
    (B : BilinForm (ZMod 2) V)
    (u v x : V)
    (hxu : C x u = B x u)
    (hxv : C x v = B x v)
    (huv : C u v = 1) :
    phase (alternatingPairRemainder B u v x) =
      phase x +
        z4OfF2 (B x v) * phase u +
        z4OfF2 (B x u) * phase v +
        evenLift (B x v * B x u) := by
  have hneg (z : V) : -z = z := by
    have hsum : z + z = ((1 : ZMod 2) + 1) • z := by
      simp [add_smul]
    have hchar : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hchar, zero_smul] at hsum
    exact neg_eq_iff_add_eq_zero.mpr hsum
  rw [alternatingPairRemainder,
    sub_eq_add_neg, hneg]
  unfold alternatingPairPart
  rw [phase.polar, phase.polar,
    phase.map_smul, phase.map_smul]
  have hcross :
      C x (B x v • u + B x u • v) = 0 := by
    simp [BilinForm.add_right, hxu, hxv]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  have hpairs :
      C (B x v • u) (B x u • v) =
        B x v * B x u := by
    simp [huv]
    ring
  rw [hcross, hpairs]
  simp [evenLift_zero]
  ring

end BooleanModFourQuadratic

end SymPlGH.Core
