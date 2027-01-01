module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticDerivativeBridge
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib
public import SymPlGH.Core.Finite.FiniteGroupCopyDerivativeGramCriterion

/-!
# A numerical two-Gram criterion for a group-copy mark

The first Gram test fixes a single coset and its constant amplitude.
Dividing by the value at one supported point then gives a unit phase
on the support subgroup. The second Gram test is exactly the quadratic
phase condition. All statements here concern finite tables; actual
gadget construction and hardness reductions are separate.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]

/-- The phase table obtained by dividing a supported coset by its
nonzero value at the selected point. -/
noncomputable def groupCopyNormalizedMarkPhase
    (mark : A → ℂ) (H : AddSubgroup A) (selected : A)
    (x : H) : ℂ :=
  mark (selected + x.val) / mark selected

/-- A constant-amplitude coset profile makes its normalized phase
unit modulus everywhere on the support subgroup. -/
theorem groupCopyNormalizedMarkPhase_norm_one
    (mark : A → ℂ) (H : AddSubgroup A) (selected : A)
    (hselected : mark selected ≠ 0)
    (hprofile : ∀ a : A,
      ‖mark a‖ = if a - selected ∈ H then ‖mark selected‖ else 0)
    (x : H) :
    ‖groupCopyNormalizedMarkPhase mark H selected x‖ = 1 := by
  have hmember : selected + x.val - selected ∈ H := by
    simpa only [add_sub_cancel_left] using x.property
  have hnorm := hprofile (selected + x.val)
  rw [ite_eq_left hmember] at hnorm
  simp [groupCopyNormalizedMarkPhase, hnorm,
    norm_ne_zero_iff.mpr hselected]

/-- The normalized complex phase expressed in the circle, after the
amplitude profile has passed its exact coset test. -/
noncomputable def groupCopyNormalizedMarkCircle
    (mark : A → ℂ) (H : AddSubgroup A) (selected : A)
    (hselected : mark selected ≠ 0)
    (hprofile : ∀ a : A,
      ‖mark a‖ = if a - selected ∈ H then ‖mark selected‖ else 0) :
    H → Circle :=
  groupCopyCirclePhase
    (groupCopyNormalizedMarkPhase_norm_one
      mark H selected hselected hprofile)

/-- The circle value of the normalised mark is the normalised mark phase. -/
@[simp] theorem groupCopyNormalizedMarkCircle_coe
    (mark : A → ℂ) (H : AddSubgroup A) (selected : A)
    (hselected : mark selected ≠ 0)
    (hprofile : ∀ a : A,
      ‖mark a‖ = if a - selected ∈ H then ‖mark selected‖ else 0)
    (x : H) :
    (groupCopyNormalizedMarkCircle mark H selected hselected
      hprofile x : ℂ) =
      groupCopyNormalizedMarkPhase mark H selected x := rfl

end SymPlGH.Core
