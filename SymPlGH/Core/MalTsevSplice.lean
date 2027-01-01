module

public import SymPlGH.Core.MalTsevCompactness

/-!
# The rectangular splice producing a Mal'tsev operation

The core of Dyer–Richerby's finite-language implication is a
three-corners argument. A relation of ternary operation tables
contains the first, second, and third projections. Project those
tables onto coordinates `(x,x,y)` and `(x,y,y)`. If this binary
projection is rectangular, its fourth corner is a Mal'tsev operation.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

/-- Three coordinates of an operation table. -/
abbrev OperationTriple (D : Type*) := D × D × D

/-- Three corners of a binary relation determine the fourth. -/
def IsRectangularBinary {X Y : Type*}
    (relation : X → Y → Prop) : Prop :=
  ∀ a b c d,
    relation a c → relation b c → relation b d →
      relation a d

/-- The three ordinary projections of a ternary operation. -/
def firstProjection {D : Type*} : D → D → D → D :=
  fun first _ _ => first

/-- The ternary projection to the second argument. -/
def secondProjection {D : Type*} : D → D → D → D :=
  fun _ second _ => second

/-- The ternary projection to the third argument. -/
def thirdProjection {D : Type*} : D → D → D → D :=
  fun _ _ third => third

/-- The same splice with abstract finite block encodings. This form
lets a primitive-positive coordinate projection supply the rectangle
without converting its `Fin` block vectors into subtype functions. -/
theorem exists_malTsev_in_of_rectangular_blocks
    {D X Y : Type*}
    (table : (D → D → D → D) → Prop)
    (leftBlock : (D → D → D → D) → X)
    (rightBlock : (D → D → D → D) → Y)
    (hleft12 : leftBlock firstProjection =
      leftBlock secondProjection)
    (hright23 : rightBlock secondProjection =
      rightBlock thirdProjection)
    (hleftDetect : ∀ operation,
      leftBlock operation = leftBlock thirdProjection →
      ∀ x y, operation x x y = y)
    (hrightDetect : ∀ operation,
      rightBlock operation = rightBlock firstProjection →
      ∀ x y, x ≠ y → operation x y y = x)
    (hfirst : table firstProjection)
    (hsecond : table secondProjection)
    (hthird : table thirdProjection)
    (hrect : IsRectangularBinary
      (fun left right =>
        ∃ operation, table operation ∧
          leftBlock operation = left ∧
          rightBlock operation = right)) :
    ∃ operation : D → D → D → D,
      table operation ∧ IsMalTsev operation := by
  have hcornerThird :
      ∃ operation, table operation ∧
        leftBlock operation = leftBlock thirdProjection ∧
        rightBlock operation = rightBlock thirdProjection :=
    ⟨thirdProjection, hthird, rfl, rfl⟩
  have hcornerSecond :
      ∃ operation, table operation ∧
        leftBlock operation = leftBlock secondProjection ∧
        rightBlock operation = rightBlock thirdProjection :=
    ⟨secondProjection, hsecond, rfl, hright23⟩
  have hcornerFirst :
      ∃ operation, table operation ∧
        leftBlock operation = leftBlock secondProjection ∧
        rightBlock operation = rightBlock firstProjection :=
    ⟨firstProjection, hfirst, hleft12, rfl⟩
  obtain ⟨operation, htable, hleft, hright⟩ :=
    hrect (leftBlock thirdProjection)
      (leftBlock secondProjection)
      (rightBlock thirdProjection)
      (rightBlock firstProjection)
      hcornerThird hcornerSecond hcornerFirst
  refine ⟨operation, htable, ?_⟩
  constructor
  · exact hleftDetect operation hleft
  · intro x y
    by_cases hxy : x = y
    · subst y
      exact hleftDetect operation hleft x x
    · exact hrightDetect operation hright x y hxy

end SymPlGH
