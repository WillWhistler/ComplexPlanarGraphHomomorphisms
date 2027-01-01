module

public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.CommonRimSubdivision
public import Mathlib.Data.Finset.Sort

/-!
# Number all common marked sites on the round rim

The basepoint avoids every named site. The actual traversal times of the
marked sites are distinct, so sorting them produces one common measured
row, independent of the rest of either drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- The measured row of a finite named boundary family, with one
fresh basepoint for the full closed traversal. -/
structure RoundRimRow (H : Plane ≃ₜ Plane) {J : Type*} (point : J → Plane) where
  base : Circle
  fresh : roundRimPoint H base ∉ range point
  label : Fin (Nat.card J) ≃ J
  time : Fin (Nat.card J) → I
  ordered : StrictMono time
  inside : ∀ i, Inside (time i)
  read : ∀ i, roundRimTraversal H base (time i) = point (label i)

namespace RoundRimRow

variable {H : Plane ≃ₜ Plane} {J : Type} {point : J → Plane} (row : RoundRimRow H point)

/-- The ordered cuts of the one original rim occurrence. -/
def cuts : OrderedEdgeCuts Unit :=
  OrderedEdgeCuts.ofSortedTimes (fun _ => Nat.card J) (fun _ => row.time)
    (fun _ => row.ordered) (fun _ => row.inside)

/-- The original rim loop with the chosen basepoint. -/
def rim : PlaneDrawing rimLoopGraph :=
  rimLoopDrawing (roundRimTraversal H row.base) (by simp)
    (roundRimTraversal_simple H row.base) (fun _ => roundRimTraversal_off_base H row.base)

/-- The rim curve traces the boundary of the disk. -/
theorem rim_range : range (row.rim.curve ()) = frontier (homeomorphicClosedDisk H) :=
  roundRimTraversal_range H row.base

/-- The base vertex of the cut rim drawing is the rim point of the base direction. -/
@[simp] theorem cutDrawing_base :
    (row.cuts.drawing row.rim).point (.inl ()) = roundRimPoint H row.base :=
  roundRimTraversal_zero H row.base

/-- The inserted vertex reads the same old site with its original name. -/
@[simp] theorem cutDrawing_label (i : Fin (Nat.card J)) :
    (row.cuts.drawing row.rim).point (.inr ⟨(),i⟩) = point (row.label i) :=
  (OrderedEdgeCuts.ofSortedTimes_drawing_cutVertex row.rim _ _ (fun _ => row.ordered)
    (fun _ => row.inside) () i).trans (row.read i)

end RoundRimRow
end PlanarHom.MultiGraph
