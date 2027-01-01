module

public import SymPlGH.Problem.DisjointBoundaryLegs
public import Mathlib.Topology.Order.Compact

/-!
# Cut disjoint exterior arcs at the first contact with a compact set

The access arc need not be polygonal. The retained initial
occurrence keeps its original endpoint and all of its earlier
parameters avoid the exterior scaffold.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- An original access arc that starts off a compact scaffold and
ends on it has a first positive contact parameter. -/
theorem exists_firstContactParameter (arc : C(I,Plane)) {S : Set Plane}
    (compact : IsCompact S) (away : arc 0 ∉ S) (meets : arc 1 ∈ S) :
    ∃ t : I, 0 < t ∧ arc t ∈ S ∧ ∀ s : I, s < t → arc s ∉ S := by
  let hit := arc ⁻¹' S
  have compactHit : IsCompact hit :=
    isCompact_univ.of_isClosed_subset (compact.isClosed.preimage arc.continuous) (Set.subset_univ _)
  obtain ⟨cut,onCut,first⟩ := compactHit.exists_isMinOn ⟨1,meets⟩ continuous_id.continuousOn
  refine ⟨cut,?_,onCut,fun t before on => before.not_ge (first on)⟩
  exact lt_of_le_of_ne cut.property.1 (fun same => away (same.symm ▸ onCut))

/-- The two named ends, injectivity, and the precise scaffold
intersection of the truncated original access arc. -/
theorem exists_initialBoundaryLeg_firstContact
    (arc : C(I,Plane)) (injective : Function.Injective arc) {S : Set Plane}
    (compact : IsCompact S) (away : arc 0 ∉ S) (meets : arc 1 ∈ S) :
    ∃ cut : I, 0 < cut ∧ arc cut ∈ S ∧
      Function.Injective (initialBoundaryLeg arc cut) ∧
      initialBoundaryLeg arc cut 0 = arc 0 ∧ initialBoundaryLeg arc cut 1 = arc cut ∧
      Set.range (initialBoundaryLeg arc cut) ∩ S = {arc cut} := by
  obtain ⟨cut,positive,onCut,first⟩ := exists_firstContactParameter arc compact away meets
  have start : initialBoundaryLeg arc cut 0 = arc 0 := by simp [initialBoundaryLeg]
  have finish : initialBoundaryLeg arc cut 1 = arc cut := by simp [initialBoundaryLeg]
  refine ⟨cut,positive,onCut,injective.comp (middleParameter_strictMono 0 cut positive).injective,start,finish,?_⟩
  ext p
  constructor
  · rintro ⟨⟨t,rfl⟩,on⟩
    rcases lt_or_eq_of_le (show t ≤ 1 from t.property.2) with before | last
    · exact False.elim (first _ (initialBoundaryLeg_parameter_lt positive before) on)
    · rw [last,finish]
      exact Set.mem_singleton _
  · rintro rfl
    exact ⟨⟨1,finish⟩,onCut⟩

end PlanarHom.MultiGraph
