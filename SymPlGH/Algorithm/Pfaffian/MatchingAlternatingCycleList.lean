module

public import SymPlGH.Algorithm.Pfaffian.MatchingAlternatingSimpleCycles
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-!
# Ordered labelled alternating cycles

Mathlib's `Equiv.Perm.toList` lists the states of one cycle in traversal
order. For a cycle factor of the matching-difference permutation, its
vertex and edge-label projections are injective. The cyclic successor
crosses exactly the labelled edge at the current state and changes the
matching tag. This list is the finite-walk interface for the planar
separation and Pfaffian sign arguments.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

variable {K : Type} {m e : ℕ}
variable (edges : Fin e → Edge K (2 * m))
variable (first second : Finset (Fin e))
variable (hfirst : IsPerfectSelection edges first)
variable (hsecond : IsPerfectSelection edges second)

/-- The tagged states of a particular alternating factor, in cyclic
traversal order from a chosen state. -/
def alternatingFactorList
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :=
  cycle.toList state

/-- Every listed state lies in the factor's support. -/
theorem alternatingFactorList_mem_support
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (witness : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hmem : witness ∈ alternatingFactorList edges first second
      hfirst hsecond cycle state) :
    witness ∈ cycle.supportFinset := by
  have h := (Equiv.Perm.mem_toList_iff.mp hmem)
  exact h.1.mem_supportFinset_iff.mp h.2

/-- When the start lies on the factor, the list is exactly its support.
This permits replacing an abstract orbit by a finite ordered walk. -/
theorem alternatingFactorList_mem_iff_support
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (witness : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    witness ∈ alternatingFactorList edges first second hfirst hsecond
      cycle state ↔ witness ∈ cycle.supportFinset := by
  constructor
  · exact alternatingFactorList_mem_support
      edges first second hfirst hsecond cycle state witness
  · intro hwitness
    apply Equiv.Perm.mem_toList_iff.mpr
    have hcycleIs : cycle.IsCycle :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).1
    exact ⟨(Equiv.Perm.isCycle_iff_sameCycle
      (Equiv.Perm.mem_supportFinset_iff.mp hstate)).mp hcycleIs |>.mpr
        (Equiv.Perm.mem_supportFinset_iff.mp hwitness), hstate⟩

/-- The factor list has the same positive even length as the support. -/
theorem alternatingFactorList_length
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset) :
    (alternatingFactorList edges first second hfirst hsecond
      cycle state).length = cycle.supportFinset.card ∧
      0 < (alternatingFactorList edges first second hfirst hsecond
        cycle state).length ∧
      Even (alternatingFactorList edges first second hfirst hsecond
        cycle state).length := by
  have hcycleIs : cycle.IsCycle :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).1
  have hneq : cycle state ≠ state := Equiv.Perm.mem_supportFinset_iff.mp hstate
  have hlength :
      (alternatingFactorList edges first second hfirst hsecond
        cycle state).length = cycle.supportFinset.card := by
    rw [alternatingFactorList, Equiv.Perm.length_toList,
      hcycleIs.cycleOf_eq hneq]
  have hcard := alternatingDifference_factor_even_card
    edges first second hfirst hsecond cycle hcycle
  exact ⟨hlength, hlength ▸ hcard.1, hlength ▸ hcard.2⟩

/-- The ordered cycle never repeats a vertex. -/
theorem alternatingFactorList_vertices_nodup
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    ((alternatingFactorList edges first second hfirst hsecond
      cycle state).map fun position => position.val.1).Nodup := by
  apply (Equiv.Perm.nodup_toList cycle state).map_on
  intro source hsource target htarget hvertex
  exact alternatingVertex_injective_on_factor
    edges first second hfirst hsecond cycle hcycle
    (alternatingFactorList_mem_support edges first second
      hfirst hsecond cycle state source hsource)
    (alternatingFactorList_mem_support edges first second
      hfirst hsecond cycle state target htarget) hvertex

/-- Every edge of the ordered factor is in the labelled matching
symmetric difference. -/
theorem alternatingFactorList_edge_mem_symmDiff
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (witness : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (_hmem : witness ∈ alternatingFactorList edges first second
      hfirst hsecond cycle state) :
    alternatingEdge edges first second hfirst hsecond witness.val ∈
      first ∆ second :=
  alternatingEdge_mem_symmDiff edges first second hfirst hsecond
    witness.val witness.property

/-- The successor in the cyclic list is the alternating-step successor. -/
theorem alternatingFactorList_next_eq_step
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (witness : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hmem : witness ∈ alternatingFactorList edges first second
      hfirst hsecond cycle state) :
    List.next (alternatingFactorList edges first second hfirst hsecond
        cycle state) witness hmem =
      alternatingDifferenceStep edges first second hfirst hsecond
        witness := by
  change (cycle.toList state).next witness hmem = _
  have hnext := Equiv.Perm.next_toList_eq_apply cycle state witness hmem
  rw [hnext]
  exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).2
    witness
    (alternatingFactorList_mem_support edges first second
      hfirst hsecond cycle state witness hmem)

/-- Each cyclic successor crosses the labelled edge at its current
state, from its current vertex to the edge's other endpoint. -/
theorem alternatingFactorList_next_vertex
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (witness : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hmem : witness ∈ alternatingFactorList edges first second
      hfirst hsecond cycle state) :
    (List.next (alternatingFactorList edges first second hfirst hsecond
      cycle state) witness hmem).val.1 =
      Edge.otherEndpoint
        (edges (alternatingEdge edges first second hfirst hsecond witness.val))
        witness.val.1 := by
  rw [alternatingFactorList_next_eq_step edges first second
    hfirst hsecond cycle hcycle state witness hmem]
  exact alternatingStep_vertex edges first second hfirst hsecond witness.val

end
end SymPlGH.Algorithm.Pfaffian
