module

public import SymPlGH.Core.Finite.FiniteGroupCopyMarkHomPullback
public import SymPlGH.Core.Finite.FiniteGroupCopyAffineSolutionKernel
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGaussNorm

/-!
# Sums of quadratic-coset marks over a coordinate fiber

Every coordinate fiber of a zero-or-quadratic-coset mark is again in
that class. Its complete value is an exact scalar times one quadratic
Gauss sum. The radical character gives the exact nonvanishing test.
These statements concern numerical tables; they do not construct a
gadget or assert that the contracted table is quadratic across all
remaining coordinates.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A supported quadratic-coset mark sums to its scalar times the
complete normalized quadratic Gauss sum on its support subgroup. -/
theorem GroupCopyQuadraticOnCoset.sum_eq_gauss
    [Fintype A]
    {mark : A → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark) :
    (∑ a : A, mark a) =
      hmark.scalar * ∑ x : hmark.subgroup, hmark.phase x := by
  classical
  calc
    (∑ a : A, mark a) =
        ∑ x : hmark.subgroup,
          mark (hmark.shift + x.val) :=
      groupCopySum_supportedCoset hmark.subgroup hmark.shift mark
        hmark.outside_coset
    _ = hmark.scalar * ∑ x : hmark.subgroup,
          hmark.phase x := by
      simp_rw [hmark.on_coset]
      rw [Finset.mul_sum]

/-- The sum is nonzero exactly when the quadratic phase has trivial
character on the radical. The support scalar is always nonzero. -/
theorem GroupCopyQuadraticOnCoset.sum_ne_zero_iff_radical_phase_one
    [Fintype A]
    {mark : A → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark) :
    (∑ a : A, mark a) ≠ 0 ↔
      ∀ r ∈ hmark.phase_quadratic.radical,
        hmark.phase r = 1 := by
  rw [hmark.sum_eq_gauss, mul_ne_zero_iff]
  constructor
  · intro hsum
    exact hmark.phase_quadratic.sum_ne_zero_iff_radical_phase_one.mp hsum.2
  · intro hrad
    exact ⟨hmark.scalar_ne_zero,
      hmark.phase_quadratic.sum_ne_zero_iff_radical_phase_one.mpr hrad⟩

/-- Insert a hidden additive coordinate while fixing the visible
coordinate. -/
def groupCopyCoordinateInclusion : B →+ A × B where
  toFun b := (0, b)
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp

end SymPlGH.Core
