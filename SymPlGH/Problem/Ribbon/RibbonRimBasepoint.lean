module

public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.RedexDiskSeamArc
public import Schoenflies.JordanClosed

/-!
# A traversal basepoint in an exposed gap

A finite disjoint family of simple cap arcs leaves a point of the
vertex rim uncovered. This applies to a single cap as well.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private theorem rim_not_subset_of_simpleArc (H : Plane ≃ₜ Plane) (P : C(I,Plane))
    (simple : Function.Injective P) (onRim : ∀ t, P t ∈ frontier (homeomorphicClosedDisk H)) :
    ¬ frontier (homeomorphicClosedDisk H) ⊆ range P := by
  intro covers
  let Q : Path (P 0) (P 1) := ⟨P,rfl,rfl⟩
  have arc := (DirectedSimpleCycle.path_isArcBetween Q simple).isArc
  have exactRange : range P = frontier (homeomorphicClosedDisk H) :=
    subset_antisymm (range_subset_iff.mpr onRim) covers
  change Schoenflies.IsArc (euclideanCoordinates '' range P) at arc
  rw [exactRange] at arc
  exact (homeomorphicClosedDisk_frontier_isJordan H).not_isPreconnected_compl
    (Schoenflies.arc_complement arc).isPreconnected

/-- The literal disjoint cap intervals leave a basepoint in a
remaining gap of their physical vertex circle. -/
theorem exists_roundRimBase_off_simpleArcs (H : Plane ≃ₜ Plane)
    {J : Type*} [Finite J] (P : J → C(I,Plane))
    (simple : ∀ j, Function.Injective (P j))
    (onRim : ∀ j t, P j t ∈ frontier (homeomorphicClosedDisk H))
    (apart : Pairwise fun i j => Disjoint (range (P i)) (range (P j))) :
    ∃ b : Circle, ∀ j t, P j t ≠ roundRimTraversal H b 0 := by
  by_cases live : Nonempty J
  · obtain ⟨j⟩ := live
    let Rim := frontier (homeomorphicClosedDisk H)
    let Cap := range (P j)
    let Rest := ⋃ i : {i : J // i ≠ j}, range (P i.val)
    have disjoint : Disjoint Cap Rest := by
      apply disjoint_left.mpr
      intro x p q
      obtain ⟨k,onK⟩ := mem_iUnion.mp q
      exact disjoint_left.mp (apart k.prop.symm) p onK
    have cap_closed : IsClosed Cap := (isCompact_range (P j).continuous).isClosed
    have restClosed : IsClosed Rest :=
      (isCompact_iUnion (fun i : {i : J // i ≠ j} => isCompact_range (P i.val).continuous)).isClosed
    have rimTogether : IsPreconnected Rim := by
      change IsPreconnected (frontier (homeomorphicClosedDisk H))
      rw [← roundRimTraversal_range H (1 : Circle)]
      exact isPreconnected_range (roundRimTraversal H 1).continuous
    have fresh : ¬ Rim ⊆ Cap ∪ Rest := by
      intro cover
      have sides : Rim ⊆ Capᶜ ∪ Restᶜ := by
        intro x _
        by_cases inOne : x ∈ Cap
        · exact Or.inr (fun hit => disjoint_left.mp disjoint inOne hit)
        · exact Or.inl inOne
      obtain ⟨x,xRim,xOff⟩ := not_subset.mp (rim_not_subset_of_simpleArc H (P j) (simple j) (onRim j))
      have first : (Rim ∩ Capᶜ).Nonempty := ⟨x,xRim,xOff⟩
      have second : (Rim ∩ Restᶜ).Nonempty :=
        ⟨P j 0,onRim j 0,fun other => disjoint_left.mp disjoint (mem_range_self 0) other⟩
      obtain ⟨y,yRim,yOffCap,yOffRest⟩ :=
        rimTogether Capᶜ Restᶜ cap_closed.isOpen_compl restClosed.isOpen_compl sides first second
      exact (cover yRim).elim yOffCap yOffRest
    obtain ⟨x,xRim,xOff⟩ := not_subset.mp fresh
    obtain ⟨b,read⟩ := exists_roundRimPoint H xRim
    refine ⟨b,?_⟩
    intro k t same
    rw [roundRimTraversal_zero,read] at same
    by_cases here : k = j
    · subst k
      exact xOff (Or.inl ⟨t,same⟩)
    · exact xOff (Or.inr (mem_iUnion_of_mem ⟨k,here⟩ ⟨t,same⟩))
  · exact ⟨1,fun j => (live ⟨j⟩).elim⟩

end PlanarHom.MultiGraph
