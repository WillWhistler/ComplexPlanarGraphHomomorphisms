module

public import SymPlGH.Problem.Swept.SweptLinearCrossing
public import SymPlGH.Source.Numeric.NumericRationalSegmentCrossing

/-!
# Read a physical contact from a rational affine chart

The computed parameters refer to the two original directed segments.
Their real casts are the unique times at the meeting. The computed
determinant bit reads the orientation of the same two directions.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

open Set Polygonal SymPlGH.Source

/-- Cast the exact chart coordinates into the plane of the drawing. -/
def rationalPointInPlane (x : RationalPlanePoint) : Plane := (x.1,x.2)

/-- The inclusion of rational points into the plane is injective. -/
theorem rationalPointInPlane_injective : Function.Injective rationalPointInPlane := by
  intro x y same
  apply Prod.ext
  · have h : (x.1 : ℝ) = (y.1 : ℝ) := congrArg Prod.fst same
    exact_mod_cast h
  · have h : (x.2 : ℝ) = (y.2 : ℝ) := congrArg Prod.snd same
    exact_mod_cast h

/-- One nonconstant segment in the same rational affine chart. -/
def rationalSweptLinearPiece (p : RationalSweptSegment) (h : p.1 ≠ p.2) : SweptLinearPiece where
  start := rationalPointInPlane p.1
  finish := rationalPointInPlane p.2
  different := fun same => h (rationalPointInPlane_injective same)

/-- The plane point of a rational difference is the difference of the plane points. -/
@[simp] theorem rationalPointInPlane_difference (x y : RationalPlanePoint) :
    rationalPointInPlane (rationalPlaneDifference x y) = rationalPointInPlane x-rationalPointInPlane y := by
  ext <;> simp [rationalPointInPlane,rationalPlaneDifference]

/-- The cross product of two rational plane points is their rational cross product. -/
@[simp] theorem cross_rationalPointInPlane (x y : RationalPlanePoint) :
    cross (rationalPointInPlane x) (rationalPointInPlane y) = (rationalPlaneCross x y : ℝ) := by
  push_cast [cross,rationalPointInPlane,rationalPlaneCross]
  rfl

namespace SweptLinearPiece

end SweptLinearPiece

end PlanarHom.MultiGraph
