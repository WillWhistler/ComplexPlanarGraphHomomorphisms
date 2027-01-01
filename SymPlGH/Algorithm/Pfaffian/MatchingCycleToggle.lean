module

public import SymPlGH.Algorithm.Pfaffian.MatchingLocalCycleReplacement

/-!
# Alternating-cycle flips as symmetric difference

The labelled-edge replacement theorem for one factor is equivalent to
toggling precisely that factor's edge set. This form is convenient for
combining disjoint geometric cycles.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- On a subset of the symmetric difference, removing first-matching
edges and inserting second-matching edges is symmetric difference with
that subset. -/
theorem selectedEdges_replace_subset_symmDiff
    {e : ℕ} (first second cycleEdges : Finset (Fin e))
    (hcycle : cycleEdges ⊆ first ∆ second) :
    (first \
      cycleEdges.filter (fun row => row ∈ first)) ∪
      cycleEdges.filter (fun row => row ∈ second) =
        first ∆ cycleEdges := by
  ext row
  have hsub : row ∈ cycleEdges → row ∈ first ∆ second :=
    fun h => hcycle h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_symmDiff] at *
  tauto

/-- Flipping one actual alternating factor gives a perfect selected set
equal to the original set toggled by precisely that factor's labelled
edges. -/
theorem alternatingFactor_localReplacement_symmDiff
    {K : Type} {k r e : ℕ}
    (edges : Fin e → Edge K (2 * (k + r)))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (cycle : Equiv.Perm
      {state : Fin (2 * (k + r)) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * (k + r)) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false) :
    ∃ representation : OrderedRepresentation edges first,
      let newChoice := localCycleReplacementChoice representation.val.2
        (alternatingFactorSecondChoice edges first second
          hfirst hsecond cycle hcycle state hstate hcard)
      IsMatchingChoice edges
        (representation.val.1 * frontCycleRotation k r) newChoice ∧
        selectedEdges newChoice =
          first ∆ alternatingFactorEdges edges first second
            hfirst hsecond cycle := by
  obtain ⟨representation, hnew, hselected⟩ :=
    alternatingFactor_localReplacement_selectedEdges
      edges first second hfirst hsecond cycle hcycle state hstate hcard hstart
  refine ⟨representation, hnew, ?_⟩
  rw [hselected]
  exact selectedEdges_replace_subset_symmDiff first second
    (alternatingFactorEdges edges first second hfirst hsecond cycle)
    (alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle)

/-- Toggle every labelled edge in the union of the cycles already
processed. -/
def collectedCycleFlip
    {e : ℕ} (first : Finset (Fin e))
    (cycles : Finset (Finset (Fin e))) : Finset (Fin e) :=
  first ∆ cycles.biUnion id

/-- Flipping no cycles leaves the first matching unchanged. -/
@[simp] theorem collectedCycleFlip_empty
    {e : ℕ} (first : Finset (Fin e)) :
    collectedCycleFlip first ∅ = first := by
  simp [collectedCycleFlip]

end
end SymPlGH.Algorithm.Pfaffian
