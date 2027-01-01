module

public import SymPlGH.Problem.Checkerboard.CheckerboardDisplacedBands
public import PlanarHom.ParallelSourceFaceCycles

/-!
# Exact black and white face darts among the two edge copies

The original face permutation is inherited on the outer darts of
parallel doubling. On an edge, the black face uses one copy and
the white face uses the other. Both copies retain the original
edge and endpoint addresses.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.ParallelSource
open Classical

open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
open MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping (blackBandDart blackBandDart_eq_iff)

variable {V E : Type} {G : MultiGraph V E} (black : Dart E → Bool)

/-- The copy on the chosen black side of an original edge. -/
def blackFaceCopy (e : E) : Fin 2 := (outerDart 1 (blackBandDart black e)).1.2

/-- The retained copy on the opposite side. -/
def whiteFaceCopy (e : E) : Fin 2 := (outerDart 1 (reversePerm E (blackBandDart black e))).1.2

/-- The original dart on its black physical copy, in either orientation. -/
def blackFaceCopyDart (a : Dart E) : Dart (E × Fin 2) := ((a.1,blackFaceCopy black a.1),a.2)

/-- The original dart on the retained copy, in either orientation. -/
def whiteFaceCopyDart (a : Dart E) : Dart (E × Fin 2) := ((a.1,whiteFaceCopy black a.1),a.2)

variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)

include contrasts in
/-- The outer dart of the first copy is the black face copy dart. -/
theorem outerDart_eq_blackFaceCopyDart (a : Dart E) (selected : black a = true) :
    outerDart 1 a = blackFaceCopyDart black a := by
  unfold blackFaceCopyDart blackFaceCopy
  rw [(blackBandDart_eq_iff black contrasts a).mpr selected]
  rfl

variable [Fintype E] [DecidableEq (Dart E)] (R : RotationRows G)

abbrev CheckerboardDoubledFaceCopies.faceTurn := R.rotation * reversePerm E
open CheckerboardDoubledFaceCopies

variable (faces : ∀ a : Dart E, black (faceTurn R a) = black a)

include contrasts faces in
/-- Crossing the original black corner traverses a genuine rim edge
of the doubled wheel, between the two exact black copy ports. -/
theorem doubledRotation_blackCorner (a : Dart E) (selected : black (reversePerm E a) = true) :
    (rows R 2).rotation (blackFaceCopyDart black a) = blackFaceCopyDart black (R.rotation a) := by
  have oldStep : faceTurn R (reversePerm E a) = R.rotation a := by
    rcases a with ⟨e,b⟩
    cases b <;> rfl
  have nextColour : black (R.rotation a) = true := (congrArg black oldStep).symm.trans
    ((faces (reversePerm E a)).trans selected)
  have update := face_outer R 1 (reversePerm E a)
  change (rows R 2).rotation (reversePerm (E × Fin 2) (outerDart 1 (reversePerm E a))) =
    outerDart 1 (faceTurn R (reversePerm E a)) at update
  rw [oldStep,outerDart_eq_blackFaceCopyDart black contrasts _ selected,
    outerDart_eq_blackFaceCopyDart black contrasts _ nextColour] at update
  have same : reversePerm (E × Fin 2) (blackFaceCopyDart black (reversePerm E a)) = blackFaceCopyDart black a := by
    rcases a with ⟨e,b⟩
    cases b <;> rfl
  rwa [same] at update

end PlanarHom.ParallelSource
