module

public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateVerticalKernel

/-!
# Coordinate fibers as vertical quadratic sums

A supported visible coordinate of a quadratic-coset mark is a
translated vertical coset. Summing its hidden coordinate equals the
mark scalar times the complete quadratic sum over the kernel of
visible-coordinate projection.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The exact coordinate-sum formula at a supplied supported point.
It includes all phase and scalar factors. -/
theorem GroupCopyQuadraticOnCoset.coordinate_sum_eq_vertical_sum
    [Fintype A] [Fintype B]
    {mark : A × B → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark)
    (x : hmark.subgroup) :
    (∑ b : B, mark
      (hmark.shift.1 + x.val.1, b)) =
      hmark.scalar *
        ∑ h : (groupCopyFirstProjection hmark.subgroup).ker,
          hmark.phase (x + h.val) := by
  classical
  let L := hmark.subgroup
  let M := groupCopyVerticalSupport L
  let H := (groupCopyFirstProjection L).ker
  let base : B := hmark.shift.2 + x.val.2
  have houtside (b : B) (hb : b - base ∉ M) :
      mark (hmark.shift.1 + x.val.1, b) = 0 := by
    apply hmark.outside_coset
    intro hs
    apply hb
    change (0, b - base) ∈ L
    have hdiff :
        (hmark.shift.1 + x.val.1, b) - hmark.shift - x.val =
          (0, b - base) := by
      ext <;> simp [base]
      abel
    rw [← hdiff]
    exact L.sub_mem hs x.property
  have hcoset (y : M) :
      mark (hmark.shift.1 + x.val.1, base + y.val) =
        hmark.scalar *
          hmark.phase (x +
            (⟨(0, y.val), y.property⟩ : L)) := by
    let z : L := ⟨(0, y.val), y.property⟩
    have hpoint :
        (hmark.shift.1 + x.val.1, base + y.val) =
          hmark.shift + (x + z).val := by
      ext <;> simp [base, z, add_assoc]
    rw [hpoint, hmark.on_coset]
  have hsum :
      (∑ y : M,
        hmark.phase (x +
          (⟨(0, y.val), y.property⟩ : L))) =
        ∑ h : H, hmark.phase (x + h.val) := by
    let e := groupCopyVerticalKernelEquiv L
    symm
    apply Fintype.sum_equiv e.toEquiv
    intro h
    congr 1
    congr 1
    apply Subtype.ext
    exact Prod.ext h.property rfl
  calc
    (∑ b : B, mark (hmark.shift.1 + x.val.1, b)) =
        ∑ y : M,
          mark (hmark.shift.1 + x.val.1, base + y.val) :=
      groupCopySum_supportedCoset M base _ houtside
    _ = hmark.scalar *
          ∑ y : M,
            hmark.phase (x +
              (⟨(0, y.val), y.property⟩ : L)) := by
      simp_rw [hcoset]
      rw [Finset.mul_sum]
    _ = hmark.scalar *
          ∑ h : H, hmark.phase (x + h.val) := by
      rw [hsum]

end SymPlGH.Core
