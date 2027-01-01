module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleEdgeBalance

/-!
# Indexing an alternating cycle in traversal order

An alternating factor's ordered list can be indexed by `Fin` of its
support cardinality. Position `i` is the `i`-th alternating step from
the chosen start. Its successor modulo the list length crosses its
labelled edge. Even and odd positions carry the two matching tags.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {K : Type} {m e : ℕ}
variable (edges : Fin e → Edge K (2 * m))
variable (first second : Finset (Fin e))
variable (hfirst : IsPerfectSelection edges first)
variable (hsecond : IsPerfectSelection edges second)

/-- Every factor can be started immediately before a first-matching
edge. The two tag classes have the same positive cardinality. -/
theorem alternatingFactor_exists_false_start
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    ∃ state ∈ cycle.supportFinset, state.val.2 = false := by
  have hpositive := (alternatingDifference_factor_even_card
    edges first second hfirst hsecond cycle hcycle).1
  have hdouble := alternatingDifference_factor_card_eq_two_mul_first
    edges first second hfirst hsecond cycle hcycle
  have hfirstPositive :
      0 < (cycle.supportFinset.filter (fun state => state.val.2 = false)).card := by
    omega
  obtain ⟨state, hstate⟩ := Finset.card_pos.mp hfirstPositive
  exact ⟨state, (Finset.mem_filter.mp hstate).1,
    (Finset.mem_filter.mp hstate).2⟩

/-- Indexed list positions are powers of the alternating-step
permutation, not merely powers of an arbitrary cycle factor. -/
theorem alternatingFactorList_getElem_eq_step_pow
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (i : Fin (alternatingFactorList edges first second hfirst hsecond
      cycle state).length) :
    (alternatingFactorList edges first second hfirst hsecond cycle state)[i.val] =
      ((alternatingDifferenceStep edges first second hfirst hsecond) ^ i.val)
        state := by
  have hcycleOf : cycle =
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleOf
        state :=
    Equiv.Perm.cycle_is_cycleOf hstate hcycle
  calc
    (alternatingFactorList edges first second hfirst hsecond cycle state)[i.val] =
        (cycle ^ i.val) state := by
          exact Equiv.Perm.getElem_toList cycle state i.val i.isLt
    _ = ((alternatingDifferenceStep edges first second
        hfirst hsecond).cycleOf state ^ i.val) state :=
          congrArg (fun p => (p ^ i.val) state) hcycleOf
    _ = ((alternatingDifferenceStep edges first second
        hfirst hsecond) ^ i.val) state := by
          exact Equiv.Perm.cycleOf_pow_apply_self _ _ _

/-- Even positions have the starting matching tag. -/
theorem alternatingFactorList_even_tag
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (i : Fin (alternatingFactorList edges first second hfirst hsecond
      cycle state).length)
    (heven : Even i.val) :
    ((alternatingFactorList edges first second hfirst hsecond
      cycle state)[i.val]).val.2 = state.val.2 := by
  rw [alternatingFactorList_getElem_eq_step_pow
    edges first second hfirst hsecond cycle hcycle state hstate i]
  obtain ⟨n, hn⟩ := heven
  rw [show i.val = 2 * n by omega]
  exact alternatingDifferenceStep_even_tag
    edges first second hfirst hsecond state n

/-- Odd positions have the opposite matching tag. -/
theorem alternatingFactorList_odd_tag
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (i : Fin (alternatingFactorList edges first second hfirst hsecond
      cycle state).length)
    (hodd : Odd i.val) :
    ((alternatingFactorList edges first second hfirst hsecond
      cycle state)[i.val]).val.2 = !state.val.2 := by
  rw [alternatingFactorList_getElem_eq_step_pow
    edges first second hfirst hsecond cycle hcycle state hstate i]
  obtain ⟨n, hn⟩ := hodd
  rw [show i.val = 2 * n + 1 by omega]
  exact alternatingDifferenceStep_odd_tag
    edges first second hfirst hsecond state n

/-- Indexed successive vertices are the endpoints of the indexed
labelled edge, including the wrap from the last vertex to the first. -/
theorem alternatingFactorList_getElem_next_vertex
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (i : Fin (alternatingFactorList edges first second hfirst hsecond
      cycle state).length) :
    let list := alternatingFactorList edges first second hfirst hsecond
      cycle state
    let nextIndex : Fin list.length :=
      ⟨(i.val + 1) % list.length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    (list[nextIndex.val]).val.1 =
      Edge.otherEndpoint
        (edges (alternatingEdge edges first second hfirst hsecond
          (list[i.val]).val))
        (list[i.val]).val.1 := by
  dsimp only
  let list := alternatingFactorList edges first second hfirst hsecond
    cycle state
  have hnodup : list.Nodup := Equiv.Perm.nodup_toList cycle state
  have hnext := List.next_getElem list hnodup i.val i.isLt
  have hvertex := alternatingFactorList_next_vertex
    edges first second hfirst hsecond cycle hcycle state
    (list[i.val]) (List.get_mem ..)
  rw [hnext] at hvertex
  exact hvertex

end
end SymPlGH.Algorithm.Pfaffian
