module

public import SymPlGH.Problem.Measured.MeasuredDisplacedFaceAccess
public import PlanarHom.OccurrenceKasteleynEdgeCollars
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import SymPlGH.Problem.PermutationOrbitCarriers
public import SymPlGH.Problem.JordanModelCoordinates
public import SymPlGH.Problem.ClosedDiskFamilies
public import Mathlib.Topology.Order.Bornology

/-!
# Closed black face discs on the same original ordered drawing

The old connected support and the lower half-plane belong to a common
unbounded complement of the black contours. Every marked old corner
approaches its own contour from that complement. The exact bounded
fills are pairwise disjoint and leave the original axis exposed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Function

variable {A : Type} (P : Equiv.Perm A)

abbrev alternate := alternatingBoundaryStep P

/-- Select the original face orbits by their original black corner names. -/
def DisplacedBlackOrbit (black : A → Bool) :=
  {o : PermutationOrbit (alternate P) //
    ∃ a, black a = true ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid (alternate P)) (a,true) = o}

/-- `DisplacedBlackOrbit P black` is finite. -/
instance displacedBlackOrbitFinite [Finite A] (black : A → Bool) :
    Finite (DisplacedBlackOrbit P black) := Finite.of_injective Subtype.val Subtype.val_injective

/-- The exact black orbit addressed by one of its original corners. -/
def displacedBlackOrbitAt (black : A → Bool) (a : A) (dark : black a = true) :
    DisplacedBlackOrbit P black :=
  ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid (alternate P)) (a,true),a,dark,rfl⟩

end PlanarHom.MultiGraph
