module

public import PlanarHom.OccurrenceKasteleynBandLanes
public import PlanarHom.OccurrenceKasteleynCircleCorners
public import PlanarHom.PlanarityLRRealizationRotationSystem

/-!
# Select the physical black side of every original band

A chosen face enters each original band at the lower fan endpoint
and leaves at the upper endpoint on the reverse dart. Its next
corner joins that upper endpoint to the next lower endpoint. The
retained original middle lane stays disjoint from every black side.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping

open Kasteleyn PlanarHom.PlanarityLRRealization unitInterval Set

variable {V E : Type} {G : MultiGraph V E}
variable (black : Dart E → Bool)

abbrev flip_checkerboardDisplacedBands (a : Dart E) : Dart E := (a.1,!a.2)

/-- The single directed occurrence whose side is black on this edge. -/
def blackBandDart (e : E) : Dart E := if black (e,true) then (e,true) else (e,false)

variable (contrasts : ∀ a, black (flip_checkerboardDisplacedBands a) = !black a)

include contrasts in
/-- This direction is determined by the exact face bit at the
literal edge occurrence. -/
theorem blackBandDart_eq_iff (a : Dart E) : blackBandDart black a.1 = a ↔ black a = true := by
  rcases a with ⟨e,b⟩
  have other : black (e,false) = !black (e,true) := contrasts (e,true)
  cases b <;> cases c : black (e,true) <;> simp [blackBandDart,c,other]

variable [DecidableEq (Dart E)] (R : RotationRows G)
variable (faces : ∀ a, black (R.rotation (flip_checkerboardDisplacedBands a)) = black a)

variable [Fintype V] [Fintype E] {d : PolygonalDrawing G} {D : d.TwoSidedStripData}
variable {positive : Bool} {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
variable (C : CircleClipping F (ContinuousMap.id I))

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
