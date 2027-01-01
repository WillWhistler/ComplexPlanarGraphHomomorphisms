module

public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateVerticalSum
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticVerticalPushforward
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkProjection

/-!
# Coordinate summation of finite-group quadratic-coset marks

Summing out one finite hidden coordinate preserves the exact
zero-or-quadratic-coset semantic class. The proof combines the
vertical quadratic Gauss-sum formula, the supported-coordinate
equivalence, and exact descent through first-coordinate projection.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A finite hidden-coordinate sum of a quadratic-coset mark is
again zero or quadratic on a single coset of the visible group. -/
theorem groupCopyEasyMark_sum_snd
    [Fintype A] [Fintype B]
    {mark : A × B → ℂ}
    (hmark : GroupCopyEasyMark mark) :
    GroupCopyEasyMark (fun a : A => ∑ b : B, mark (a, b)) := by
  classical
  rcases hmark with hzero | hnonzero
  · left
    funext a
    simp [hzero]
  obtain ⟨hquad⟩ := hnonzero
  let L := hquad.subgroup
  let π : L →+ A := groupCopyFirstProjection L
  let H := π.ker
  let F : L → ℂ := fun x =>
    ∑ h : H, hquad.phase (x + h.val)
  have hF : GroupCopyEasyMark F :=
    hquad.phase_quadratic.vertical_sum_easy H
  have hfactor (x : L) :
      (∑ b : B, mark (hquad.shift.1 + π x, b)) =
        hquad.scalar * F x := by
    exact hquad.coordinate_sum_eq_vertical_sum x
  have houtside (a : A) (ha : a - hquad.shift.1 ∉ π.range) :
      (∑ b : B, mark (a, b)) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    apply hquad.outside_coset
    intro hs
    apply ha
    refine ⟨⟨(a, b) - hquad.shift, hs⟩, ?_⟩
    simp [π, groupCopyFirstProjection]
  exact groupCopyEasyMark_project F hF π hquad.shift.1
    hquad.scalar hquad.scalar_ne_zero
    (fun a : A => ∑ b : B, mark (a, b)) hfactor houtside

end SymPlGH.Core
