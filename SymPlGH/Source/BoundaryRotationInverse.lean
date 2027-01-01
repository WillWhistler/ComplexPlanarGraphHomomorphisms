module

public import SymPlGH.Source.BoundaryRotation

/-!
# Backward cyclic boundary rotation

The inverse shift chooses the next outer port as the first one. It is a
cyclic relabelling, so its boundary-closed map is identical and it
preserves componentwise planarity.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Move the first boundary position to the last position. -/
@[reducible]
def rotateBoundaryBack (code : ShapeCode) : ShapeCode :=
  code.relabelBoundary (finRotate code.boundaryCount).symm

/-- Rotating the boundary back keeps a code well formed. -/
theorem rotateBoundaryBack_wellFormed
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    code.rotateBoundaryBack.WellFormed :=
  code.relabelBoundary_wellFormed hwellFormed
    (finRotate code.boundaryCount).symm

/-- Rotating the boundary back undoes the rotation. -/
@[simp] theorem rotateBoundaryBack_rotateBoundary
    (code : ShapeCode) :
    code.rotateBoundaryBack.rotateBoundary = code := by
  rw [rotateBoundaryBack, rotateBoundary,
    relabelBoundary_relabelBoundary]
  simp [relabelBoundary]

/-- Rotating the boundary undoes the backward rotation. -/
@[simp] theorem rotateBoundary_rotateBoundaryBack
    (code : ShapeCode) :
    code.rotateBoundary.rotateBoundaryBack = code := by
  rw [rotateBoundary, rotateBoundaryBack,
    relabelBoundary_relabelBoundary]
  simp [relabelBoundary]

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- Moving the first boundary position to the last changes no closed-map
rotation or pairing. -/
theorem canonicalMap_rotateBoundaryBack
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    canonicalMap code.rotateBoundaryBack
      (code.rotateBoundaryBack_wellFormed hwellFormed) =
      canonicalMap code hwellFormed := by
  let back := code.rotateBoundaryBack
  let hback := code.rotateBoundaryBack_wellFormed hwellFormed
  have hforward := canonicalMap_rotateBoundary back hback
  simpa only [back, ShapeCode.rotateBoundaryBack_rotateBoundary] using
    hforward.symm

/-- Rotating the boundary back keeps the canonical map planar. -/
theorem rotateBoundaryBack_isPlanar
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (hplanar : (canonicalMap code hwellFormed).IsPlanar) :
    (canonicalMap code.rotateBoundaryBack
      (code.rotateBoundaryBack_wellFormed hwellFormed)).IsPlanar := by
  rw [canonicalMap_rotateBoundaryBack]
  exact hplanar

end SymPlGH.Source
