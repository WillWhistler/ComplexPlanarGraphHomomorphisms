module

public import SymPlGH.Problem.ClippedRedexBandDisk
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Enclose one literal occurrence without enclosing obstacles

An open neighbourhood of a compact straightened occurrence
contains a closed rectangular chart around it. A Jordan disk
whose rim stays in that chart stays in the same closed region.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric

/-- A compact Jordan disk lies in any ambient closed disk
that contains its frontier. -/
theorem homeomorphicClosedDisk_subset_of_frontier_subset (K H : Plane ≃ₜ Plane)
    (rim : frontier (homeomorphicClosedDisk K) ⊆ homeomorphicClosedDisk H) :
    homeomorphicClosedDisk K ⊆ homeomorphicClosedDisk H := by
  let W := (homeomorphicClosedDisk H)ᶜ
  have conn : IsPreconnected W := (homeomorphicClosedDisk_boundarySides H).2.2.2.1
  have away : Disjoint W (frontier (homeomorphicClosedDisk K)) :=
    Set.disjoint_left.mpr (fun _ h k => h (rim k))
  have escape : ∃ p ∈ W, p ∉ homeomorphicClosedDisk K := by
    by_contra! enclosed
    have covers : homeomorphicClosedDisk H ∪ homeomorphicClosedDisk K = univ := by
      apply Set.Subset.antisymm (subset_univ _)
      intro p _
      by_cases h : p ∈ homeomorphicClosedDisk H
      · exact Or.inl h
      · exact Or.inr (enclosed p h)
    have compactAll : IsCompact (univ : Set Plane) := covers ▸
      (homeomorphicClosedDisk_isCompact H).union (homeomorphicClosedDisk_isCompact K)
    exact ((not_compactSpace_iff (X := Plane)).mpr inferInstance (isCompact_univ_iff.mp compactAll))
  obtain ⟨p,atP,left⟩ := escape
  have outside := IsPreconnected.subset_exterior_of_clearDiskRim conn K away atP left
  intro x inK
  by_contra off
  exact outside off inK

end PlanarHom.MultiGraph
