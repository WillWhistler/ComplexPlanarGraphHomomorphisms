module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseShift

/-!
# Pulling an easy mark onto an affine solution subgroup

A global feasible assignment is a selected point plus a homomorphic
image of a kernel element. Restricting one easy group-copy mark to
such an affine family gives its value at the selected point times a
normalized quadratic phase. The normalization preserves the entire
complex scalar and phase exactly.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {M : AddSubgroup B} {mark : A → ℂ}

/-- The normalized restriction of a mark to an affine image of a
subgroup, with the image expressed in its support coordinates. -/
noncomputable def groupCopyAffineMarkPhase
    (hmark : GroupCopyQuadraticOnCoset mark)
    (a : hmark.subgroup) (f : M →+ hmark.subgroup)
    (x : M) : ℂ :=
  mark (hmark.shift + (a + f x).val) /
    mark (hmark.shift + a.val)

/-- The normalized affine mark is exactly a translated local phase
pulled back along the kernel-to-support homomorphism. -/
theorem groupCopyAffineMarkPhase_eq
    (hmark : GroupCopyQuadraticOnCoset mark)
    (a : hmark.subgroup) (f : M →+ hmark.subgroup)
    (x : M) :
    groupCopyAffineMarkPhase hmark a f x =
      groupCopyShiftPhase hmark.phase a (f x) := by
  simp only [groupCopyAffineMarkPhase, groupCopyShiftPhase,
    hmark.on_coset]
  field_simp [hmark.scalar_ne_zero,
    hmark.phase_quadratic.ne_zero a]

/-- Every affine pullback of an easy mark has a quadratic normalized
phase on the global solution subgroup. -/
theorem groupCopyAffineMarkPhase_quadratic
    (hmark : GroupCopyQuadraticOnCoset mark)
    (a : hmark.subgroup) (f : M →+ hmark.subgroup) :
    GroupCopyQuadraticPhase M
      (groupCopyAffineMarkPhase hmark a f) := by
  have hphase := (hmark.phase_quadratic.shift a).comp f
  have heq : groupCopyAffineMarkPhase hmark a f =
      fun x => groupCopyShiftPhase hmark.phase a (f x) := by
    funext x
    exact groupCopyAffineMarkPhase_eq hmark a f x
  rw [heq]
  exact hphase

end SymPlGH.Core
