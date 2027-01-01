module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleToggle

/-!
# Combining disjoint perfect-matching flips

If toggling either of two disjoint labelled edge sets separately keeps
a perfect matching, toggling their union also keeps a perfect matching.
The key local fact is that a valid toggle cannot touch a vertex whose
original selected edge is not toggled. This avoids requiring a new
alternating-cycle decomposition after each flip.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- If the original matching edge at a vertex is not toggled, a
different toggled edge cannot touch that vertex while the new set
remains a perfect matching. -/
theorem perfectFlip_no_incident_of_base_edge_not_mem
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (base flip : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hflipped : IsPerfectSelection edges (base ∆ flip))
    (vertex : Fin (2 * m))
    (hnot : perfectEdgeAtVertex edges base hbase vertex ∉ flip)
    (row : Fin e) (hrow : row ∈ flip)
    (hincident : (edges row).Incident vertex) : False := by
  let original := perfectEdgeAtVertex edges base hbase vertex
  have horiginalBase : original ∈ base :=
    perfectEdgeAtVertex_mem edges base hbase vertex
  have horiginalIncident : (edges original).Incident vertex :=
    perfectEdgeAtVertex_incident edges base hbase vertex
  have horiginalFlip : original ∈ base ∆ flip :=
    Finset.mem_symmDiff.mpr (Or.inl ⟨horiginalBase, hnot⟩)
  have hrowNotBase : row ∉ base := by
    intro hrowBase
    have heq := eq_perfectEdgeAtVertex_of_mem_incident
      edges base hbase vertex row hrowBase hincident
    exact hnot (heq ▸ hrow)
  have hrowFlip : row ∈ base ∆ flip :=
    Finset.mem_symmDiff.mpr (Or.inr ⟨hrow, hrowNotBase⟩)
  have hrowEq := eq_perfectEdgeAtVertex_of_mem_incident
    edges (base ∆ flip) hflipped vertex row hrowFlip hincident
  have horiginalEq := eq_perfectEdgeAtVertex_of_mem_incident
    edges (base ∆ flip) hflipped vertex original horiginalFlip
      horiginalIncident
  have hsame : row = original := hrowEq.trans horiginalEq.symm
  have hOriginalMem : original ∈ flip := by
    rw [← hsame]
    exact hrow
  exact hnot hOriginalMem

/-- Flipping one tagged alternating factor always produces a perfect
matching, including a factor that covers only part of the graph. -/
theorem alternatingFactor_flip_perfect
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    IsPerfectSelection edges
      (first ∆ alternatingFactorEdges edges first second
        hfirst hsecond cycle) := by
  obtain ⟨state, hstate, hstart⟩ :=
    alternatingFactor_exists_false_start edges first second
      hfirst hsecond cycle hcycle
  obtain ⟨k, heven⟩ :=
    (alternatingDifference_factor_even_card
      edges first second hfirst hsecond cycle hcycle).2
  have hcard : cycle.supportFinset.card = 2 * k := by omega
  have hk : k ≤ m := alternatingFactor_pairCount_le
    edges first second hfirst hsecond cycle hcycle state hstate hcard
  obtain ⟨r, hm⟩ := Nat.exists_eq_add_of_le hk
  subst m
  obtain ⟨representation, hnew, hselected⟩ :=
    alternatingFactor_localReplacement_symmDiff
      edges first second hfirst hsecond cycle hcycle state hstate hcard hstart
  rw [← hselected]
  exact matchingChoice_perfectSelection edges
    (representation.val.1 * frontCycleRotation k r)
    (localCycleReplacementChoice representation.val.2
      (alternatingFactorSecondChoice edges first second
        hfirst hsecond cycle hcycle state hstate hcard)) hnew

end
end SymPlGH.Algorithm.Pfaffian
