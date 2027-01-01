module

public import SymPlGH.Core.Finite.FiniteGroupCopyRouting

/-!
# Quadratic coset marks on a finite abelian group-copy core

The easy side allows zero tensors and, on a common actual
finite abelian group-copy core, one nonzero constant-modulus
quadratic phase on a single coset. The assignment group can itself
be a finite power of the core group, so this interface covers all
fixed arities and arbitrary zero patterns.

This is an exact semantic predicate, not a recognition algorithm or
an assertion that a supplied palette has an actual copying core.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]

/-- The polarization of a nowhere-zero phase on an additive subgroup.
The quadratic condition below asks this function to be additive in
each argument after viewing the output multiplicatively. -/
noncomputable def groupCopyPolarization
    (L : AddSubgroup A) (phase : L → ℂ)
    (x y : L) : ℂ :=
  phase (x + y) / (phase x * phase y)

/-- A unit-modulus quadratic phase with a bicharacter polarization.
No odd-order, free-module or polynomial-coordinate assumption is made. -/
structure GroupCopyQuadraticPhase
    (L : AddSubgroup A) (phase : L → ℂ) : Prop where
  at_zero : phase 0 = 1
  norm_one : ∀ x, ‖phase x‖ = 1
  polar_add_left : ∀ x y z,
    groupCopyPolarization L phase (x + y) z =
      groupCopyPolarization L phase x z *
        groupCopyPolarization L phase y z
  polar_add_right : ∀ x y z,
    groupCopyPolarization L phase x (y + z) =
      groupCopyPolarization L phase x y *
        groupCopyPolarization L phase x z

/-- A quadratic phase on a subgroup takes no zero value. -/
theorem GroupCopyQuadraticPhase.ne_zero
    {L : AddSubgroup A} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (x : L) : phase x ≠ 0 := by
  intro hzero
  have hnorm := hphase.norm_one x
  simp [hzero] at hnorm

/-- A mark is quadratic on exactly one coset: its nonzero values are
one scalar times a unit quadratic phase, and it vanishes outside. -/
structure GroupCopyQuadraticOnCoset
    (mark : A → ℂ) where
  subgroup : AddSubgroup A
  shift : A
  scalar : ℂ
  scalar_ne_zero : scalar ≠ 0
  phase : subgroup → ℂ
  phase_quadratic : GroupCopyQuadraticPhase subgroup phase
  on_coset : ∀ x : subgroup,
    mark (shift + x.val) = scalar * phase x
  outside_coset : ∀ a : A,
    a - shift ∉ subgroup → mark a = 0

/-- The class allowed on the easy side of the complete one-sort
group-copy theorem. -/
def GroupCopyEasyMark (mark : A → ℂ) : Prop :=
  mark = 0 ∨ Nonempty (GroupCopyQuadraticOnCoset mark)

/-- A quadratic coset mark takes its scalar value at the coset shift. -/
theorem GroupCopyQuadraticOnCoset.at_shift
    {mark : A → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark) :
    mark hmark.shift = hmark.scalar := by
  have h := hmark.on_coset (0 : hmark.subgroup)
  simpa [hmark.phase_quadratic.at_zero] using h

/-- The parameter subgroup gives exactly the support of a nonzero
quadratic-coset mark. -/
theorem GroupCopyQuadraticOnCoset.support_iff
    {mark : A → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark)
    (a : A) :
    mark a ≠ 0 ↔ a - hmark.shift ∈ hmark.subgroup := by
  constructor
  · intro hnonzero
    by_contra houtside
    exact hnonzero (hmark.outside_coset a houtside)
  · intro hinside
    let x : hmark.subgroup := ⟨a - hmark.shift, hinside⟩
    have hcoordinate : hmark.shift + x.val = a := by
      dsimp [x]
      abel
    rw [← hcoordinate, hmark.on_coset x]
    exact mul_ne_zero hmark.scalar_ne_zero
      (hmark.phase_quadratic.ne_zero x)

end SymPlGH.Core
