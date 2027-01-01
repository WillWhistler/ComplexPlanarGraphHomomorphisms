module

public import PlanarHom.PlanarNeighborhoods
public import Mathlib.Topology.Connected.Clopen

/-!
# Bounded curve fills facing one common unbounded region

A point of exterior access on each boundary suffices. The whole
unbounded region stays outside every fill. Connectedness of the
other boundaries and their fills then excludes nesting.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

open Set

private theorem connected_avoidsBoundary {region side curve : Set Plane}
    (connected : IsPreconnected region) (openSide : IsOpen side) (closedFill : IsClosed (side ∪ curve))
    (off : Disjoint region curve) : region ⊆ side ∨ region ⊆ (side ∪ curve)ᶜ := by
  apply IsPreconnected.subset_or_subset openSide closedFill.isOpen_compl ?_ ?_ connected
  · exact Set.disjoint_left.mpr (fun _ inside outside => outside (Or.inl inside))
  · intro p belongs
    by_cases inside : p ∈ side
    · exact Or.inl inside
    · exact Or.inr (fun fill => fill.elim inside (Set.disjoint_left.mp off belongs))

/-- Pairwise disjoint closed curves with connected closed fills do
have pairwise disjoint fills if each curve has one accessible point
from the same unbounded region of their complement. -/
theorem pairwise_disjointCurveFills_of_commonExterior {I : Type} (curve inside : I → Set Plane)
    (closedFill : ∀ i, IsClosed (inside i ∪ curve i)) (openInside : ∀ i, IsOpen (inside i))
    (connectedBoundary : ∀ i, IsPreconnected (curve i))
    (connectedFill : ∀ i, IsPreconnected (inside i ∪ curve i))
    (boundedFill : ∀ i, Bornology.IsBounded (inside i ∪ curve i))
    (apart : Pairwise (fun i j => Disjoint (curve i) (curve j)))
    {U : Set Plane} (connected : IsPreconnected U) (unbounded : ¬ Bornology.IsBounded U)
    (off : ∀ i, Disjoint U (curve i)) (access : ∀ i, (curve i ∩ closure U).Nonempty) :
    Pairwise (fun i j => Disjoint (inside i ∪ curve i) (inside j ∪ curve j)) := by
  have exterior (i : I) : U ⊆ (inside i ∪ curve i)ᶜ := by
    rcases connected_avoidsBoundary connected (openInside i) (closedFill i) (off i) with bounded | exterior
    · exact False.elim (unbounded ((boundedFill i).subset (fun p hp => Or.inl (bounded hp))))
    · exact exterior
  have awayFromInside (i : I) : closure U ⊆ (inside i)ᶜ :=
    closure_minimal (fun p hp hit => exterior i hp (Or.inl hit)) (openInside i).isClosed_compl
  have boundaryOutside {i j : I} (different : i ≠ j) : curve i ⊆ (inside j ∪ curve j)ᶜ := by
    rcases connected_avoidsBoundary (connectedBoundary i) (openInside j) (closedFill j) (apart different) with nested | outside
    · obtain ⟨p,boundary,reachable⟩ := access i
      exact False.elim (awayFromInside j reachable (nested boundary))
    · exact outside
  intro i j different
  have offOther : Disjoint (inside i ∪ curve i) (curve j) :=
    Set.disjoint_left.mpr (fun _ inFill onCurve => boundaryOutside different.symm onCurve inFill)
  rcases connected_avoidsBoundary (connectedFill i) (openInside j) (closedFill j) offOther with nested | outside
  · obtain ⟨p,boundary,reachable⟩ := access i
    exact False.elim (awayFromInside j reachable (nested (Or.inr boundary)))
  · exact Set.disjoint_left.mpr (fun _ inFirst inSecond => outside inFirst inSecond)

end PlanarHom.MultiGraph
