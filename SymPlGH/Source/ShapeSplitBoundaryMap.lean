module

public import SymPlGH.Source.CanonicalRotation

/-!
# A leaf-split map for an open shape

The canonical map joins every exposed boundary flag into one ordered
outer vertex. For geometric forest arguments it is useful first to
regard each exposed flag as its own degree-one vertex, retaining the
same internal vertex rotations and edge pairing. This file defines
that finite map; it makes no planarity claim.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- Internal port rotations are unchanged, while every boundary slot
is fixed as a separate degree-one vertex. -/
noncomputable def splitBoundarySlotRotation (code : ShapeCode) :
    Equiv.Perm (FlagSlot code) :=
  Equiv.sumCongr
    (Equiv.sigmaCongrRight fun vertex =>
      (finRotate (code.arity vertex)).symm)
    (Equiv.refl (Fin code.boundaryCount))

/-- The corresponding permutation of the actual physical flags. -/
noncomputable def splitBoundaryRotation
    (code : ShapeCode) (hwell : code.WellFormed) :
    Equiv.Perm (Fin code.flag_count) :=
  (flagSlotEquiv code hwell).symm.trans
    ((splitBoundarySlotRotation code).trans (flagSlotEquiv code hwell))

/-- The split boundary rotation sends each port slot to the cyclically previous port of its vertex. -/
@[simp] theorem splitBoundaryRotation_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (slot : Fin (code.arity vertex)) :
    splitBoundaryRotation code hwell (code.portFlag vertex slot) =
      code.portFlag vertex ((finRotate (code.arity vertex)).symm slot) := by
  simp [splitBoundaryRotation, splitBoundarySlotRotation]

/-- The split boundary rotation fixes boundary slots. -/
@[simp] theorem splitBoundaryRotation_boundary
    (code : ShapeCode) (hwell : code.WellFormed)
    (boundary : Fin code.boundaryCount) :
    splitBoundaryRotation code hwell (code.boundaryFlag boundary) =
      code.boundaryFlag boundary := by
  simp [splitBoundaryRotation, splitBoundarySlotRotation]

end SymPlGH.Source
