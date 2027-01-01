module

public import SymPlGH.Problem.NumberFieldRoots
public import SymPlGH.Statement.PlanarCountingCore

/-!
# Roots of unity of a fixed exact graph-counting field

An `ExactFieldPresentation` has the same finite rational-coordinate
basis as a Holant presentation. The number-field
torsion theorem gives a finite root set and a finite image under any
complex realization. The latter supplies the finite palette premise
for projective power-kernel arguments once their entries have been
placed in this fixed field.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- Roots of unity in a fixed exact presentation form a finite set. -/
theorem ExactFieldPresentation.finite_roots_of_unity
    (E : ExactFieldPresentation) :
    ({z : E.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set E.K).Finite := by
  let P : SymPlGH.Statement.Presentation 0 := {
    K := E.K
    dimension := E.dimension
    coordinates := E.coordinates
    intoQbar := E.intoQbar
    palette := { left := [], right := [] }
  }
  exact SymPlGH.Problem.finite_roots_of_unity_of_presentation P

/-- The complex images of roots of unity of the fixed field form a finite set. -/
theorem ExactFieldPresentation.finite_complex_root_images
    (E : ExactFieldPresentation) (φ : E.K →+* ℂ) :
    (φ '' {z : E.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}).Finite := by
  exact E.finite_roots_of_unity.image φ

end PlanarCounting.Statement
