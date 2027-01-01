module

public import SymPlGH.Algorithm.Pfaffian.MatchingAlternatingWalk
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Cycle factors of a matching symmetric difference

The alternating-step permutation factors into disjoint cycles on tagged
states. Each factor has even, positive length. Every labelled edge in the
symmetric difference is traversed by a state in one of these factors. The
tags retain distinct parallel edges; the two directions around a geometric
cycle are still separate permutation factors.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Switch which matching is traversed next, leaving the vertex fixed.
The predicate defining the restricted state space depends only on the
vertex. -/
def alternatingTagFlip
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1} where
  toFun := fun state => ⟨(state.val.1, !state.val.2), state.property⟩
  invFun := fun state => ⟨(state.val.1, !state.val.2), state.property⟩
  left_inv := by
    intro state
    apply Subtype.ext
    obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
    cases tag <;> rfl
  right_inv := by
    intro state
    apply Subtype.ext
    obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
    cases tag <;> rfl

/-- Reverse the traversal of one labelled matching edge while retaining
its matching tag. It is the tag flip after an alternating step. -/
def alternatingEdgeReverse
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1} :=
  alternatingTagFlip edges first second hfirst hsecond *
    alternatingDifferenceStep edges first second hfirst hsecond

/-- Reversing an alternating step tagged `false` moves to the mate in the first matching. -/
@[simp] theorem alternatingEdgeReverse_false
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m))
    (hdiff : DiffersAt edges first second hfirst hsecond vertex) :
    (alternatingEdgeReverse edges first second hfirst hsecond
      ⟨(vertex, false), hdiff⟩).val =
      (matchingMate edges first hfirst vertex, false) := rfl

/-- Reversing an alternating step tagged `true` moves to the mate in the second matching. -/
@[simp] theorem alternatingEdgeReverse_true
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m))
    (hdiff : DiffersAt edges first second hfirst hsecond vertex) :
    (alternatingEdgeReverse edges first second hfirst hsecond
      ⟨(vertex, true), hdiff⟩).val =
      (matchingMate edges second hsecond vertex, true) := rfl

/-- Edge reversal is fixed-point-free and has order two. -/
theorem alternatingEdgeReverse_involutive
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    Function.Involutive
      (alternatingEdgeReverse edges first second hfirst hsecond) := by
  intro state
  apply Subtype.ext
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag
  · simp [alternatingEdgeReverse, alternatingTagFlip,
      alternatingDifferenceStep, alternatingStep,
      matchingMate_involutive edges first hfirst vertex]
  · simp [alternatingEdgeReverse, alternatingTagFlip,
      alternatingDifferenceStep, alternatingStep,
      matchingMate_involutive edges second hsecond vertex]

/-- Reversing an edge of an alternating cycle between two perfect selections gives a different
    edge. -/
theorem alternatingEdgeReverse_ne_self
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingEdgeReverse edges first second hfirst hsecond state ≠
      state := by
  intro hfixed
  have hval := congrArg Subtype.val hfixed
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag
  · have hmate : matchingMate edges first hfirst vertex = vertex :=
      congrArg Prod.fst hval
    exact matchingMate_ne edges first hfirst vertex hmate
  · have hmate : matchingMate edges second hsecond vertex = vertex :=
      congrArg Prod.fst hval
    exact matchingMate_ne edges second hsecond vertex hmate

/-- Edge reversal retains the selected labelled edge. -/
theorem alternatingEdge_reverse_eq
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingEdge edges first second hfirst hsecond
      (alternatingEdgeReverse edges first second hfirst hsecond state).val =
    alternatingEdge edges first second hfirst hsecond state.val := by
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag
  · exact perfectEdgeAtVertex_matchingMate edges first hfirst vertex
  · exact perfectEdgeAtVertex_matchingMate edges second hsecond vertex

/-- An edge incident to both vertices connects them, unless they are
the same endpoint. This form retains the labelled edge itself. -/
theorem Edge.eq_or_otherEndpoint_of_incident
    {K : Type} {n : ℕ}
    (edge : Edge K n) (first second : Fin n)
    (hfirst : edge.Incident first)
    (hsecond : edge.Incident second) :
    second = first ∨ second = edge.otherEndpoint first := by
  rcases hfirst with hfirst | hfirst <;>
    rcases hsecond with hsecond | hsecond
  · exact Or.inl (hsecond.trans hfirst.symm)
  · right
    simp [Edge.otherEndpoint, hfirst, hsecond]
  · right
    have hnot : first ≠ edge.source := by
      intro h
      exact edge.distinct (h.symm.trans hfirst)
    change second = if first = edge.source then edge.target else edge.source
    rw [ite_eq_right hnot]
    exact hsecond
  · exact Or.inl (hsecond.trans hfirst.symm)

/-- A labelled edge in the symmetric difference belongs to just one
matching, so any two states traversing it have the same tag. -/
theorem alternatingEdge_eq_implies_same_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (source target : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hrow : alternatingEdge edges first second hfirst hsecond source.val =
      alternatingEdge edges first second hfirst hsecond target.val) :
    source.val.2 = target.val.2 := by
  obtain ⟨⟨v, sourceTag⟩, hv⟩ := source
  obtain ⟨⟨w, targetTag⟩, hw⟩ := target
  cases sourceTag <;> cases targetTag
  · rfl
  · change perfectEdgeAtVertex edges first hfirst v =
      perfectEdgeAtVertex edges second hsecond w at hrow
    have hmem : perfectEdgeAtVertex edges first hfirst v ∈ second := by
      rw [hrow]
      exact perfectEdgeAtVertex_mem edges second hsecond w
    have hsame := eq_perfectEdgeAtVertex_of_mem_incident
      edges second hsecond v _ hmem
      (perfectEdgeAtVertex_incident edges first hfirst v)
    exact False.elim (hv hsame)
  · change perfectEdgeAtVertex edges second hsecond v =
      perfectEdgeAtVertex edges first hfirst w at hrow
    have hmem : perfectEdgeAtVertex edges second hsecond v ∈ first := by
      rw [hrow]
      exact perfectEdgeAtVertex_mem edges first hfirst w
    have hsame := eq_perfectEdgeAtVertex_of_mem_incident
      edges first hfirst v _ hmem
      (perfectEdgeAtVertex_incident edges second hsecond v)
    exact False.elim (hv hsame.symm)
  · rfl

/-- The fibre of a labelled edge among differing tagged states consists
of its two endpoint traversals. Edge reversal exchanges the two. -/
theorem alternatingEdge_eq_iff_eq_or_reverse
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (source target : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingEdge edges first second hfirst hsecond source.val =
        alternatingEdge edges first second hfirst hsecond target.val ↔
      target = source ∨
        target = alternatingEdgeReverse edges first second
          hfirst hsecond source := by
  constructor
  · intro hrow
    have htag := alternatingEdge_eq_implies_same_tag
      edges first second hfirst hsecond source target hrow
    obtain ⟨⟨v, sourceTag⟩, hv⟩ := source
    obtain ⟨⟨w, targetTag⟩, hw⟩ := target
    cases sourceTag <;> cases targetTag
    · change perfectEdgeAtVertex edges first hfirst v =
        perfectEdgeAtVertex edges first hfirst w at hrow
      have hinc : (edges (perfectEdgeAtVertex edges first hfirst v)).Incident w := by
        rw [hrow]
        exact perfectEdgeAtVertex_incident edges first hfirst w
      rcases Edge.eq_or_otherEndpoint_of_incident
          (edges (perfectEdgeAtVertex edges first hfirst v)) v w
            (perfectEdgeAtVertex_incident edges first hfirst v) hinc with
        hsame | hmate
      · left
        apply Subtype.ext
        simp [hsame]
      · right
        apply Subtype.ext
        simpa [matchingMate] using hmate
    · simp at htag
    · simp at htag
    · change perfectEdgeAtVertex edges second hsecond v =
        perfectEdgeAtVertex edges second hsecond w at hrow
      have hinc : (edges (perfectEdgeAtVertex edges second hsecond v)).Incident w := by
        rw [hrow]
        exact perfectEdgeAtVertex_incident edges second hsecond w
      rcases Edge.eq_or_otherEndpoint_of_incident
          (edges (perfectEdgeAtVertex edges second hsecond v)) v w
            (perfectEdgeAtVertex_incident edges second hsecond v) hinc with
        hsame | hmate
      · left
        apply Subtype.ext
        simp [hsame]
      · right
        apply Subtype.ext
        simpa [matchingMate] using hmate
  · intro h
    rcases h with rfl | rfl
    · rfl
    · exact (alternatingEdge_reverse_eq edges first second
        hfirst hsecond source).symm

/-- No differing tagged state is fixed by an alternating step: the tag
changes on every step. -/
theorem alternatingDifferenceStep_ne_self
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingDifferenceStep edges first second hfirst hsecond state ≠
      state := by
  intro hfixed
  have hval := congrArg Subtype.val hfixed
  have htag := congrArg Prod.snd hval
  simp only [alternatingDifferenceStep,
    Equiv.Perm.subtypePerm_apply,
    alternatingStep_tag] at htag
  cases state.val.2 <;> simp at htag

/-- The cycle selected by a differing state is a nontrivial cycle
factor of the alternating-step permutation. -/
theorem alternatingDifference_cycleOf_mem_factors
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    (alternatingDifferenceStep edges first second hfirst hsecond).cycleOf
        state ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset := by
  classical
  rw [Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff,
    Equiv.Perm.mem_supportFinset_iff]
  exact alternatingDifferenceStep_ne_self edges first second
    hfirst hsecond state

/-- The support of the factor through a state has even cardinality.
This uses the factor's own period, not the order of the full permutation. -/
theorem alternatingDifference_cycleOf_even_card
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    Even (((alternatingDifferenceStep edges first second hfirst hsecond).cycleOf
      state).supportFinset.card) := by
  classical
  let step := alternatingDifferenceStep edges first second hfirst hsecond
  have hnonfixed : step state ≠ state :=
    alternatingDifferenceStep_ne_self edges first second
      hfirst hsecond state
  have hcycle : (step.cycleOf state).IsCycle :=
    Equiv.Perm.isCycle_cycleOf step hnonfixed
  have hclosed : (step ^ (step.cycleOf state).supportFinset.card) state =
      state := by
    rw [← hcycle.orderOf, ← Equiv.Perm.cycleOf_pow_apply_self,
      pow_orderOf_eq_one]
    rfl
  exact alternatingDifferenceStep_closed_even edges first second
    hfirst hsecond state _ hclosed

/-- Every alternating cycle factor has positive even length. -/
theorem alternatingDifference_factor_even_card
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
    0 < cycle.supportFinset.card ∧ Even cycle.supportFinset.card := by
  classical
  obtain ⟨state, hstate⟩ :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).1.nonempty_supportFinset
  have hident : cycle =
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleOf
        state :=
    Equiv.Perm.cycle_is_cycleOf hstate hcycle
  refine ⟨Finset.card_pos.mpr ⟨state, hstate⟩, ?_⟩
  rw [hident]
  exact alternatingDifference_cycleOf_even_card
    edges first second hfirst hsecond state

/-- A cycle factor alternates its two matching tags equally often.
The step itself supplies a bijection between the two tagged halves. -/
theorem alternatingDifference_factor_tag_balance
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
    (cycle.supportFinset.filter (fun state => state.val.2 = false)).card =
      (cycle.supportFinset.filter (fun state => state.val.2 = true)).card := by
  classical
  let step := alternatingDifferenceStep edges first second hfirst hsecond
  have hcycles : step.IsCycleOn cycle.supportFinset :=
    Equiv.Perm.isCycleOn_supportFinset_of_mem_cycleFactorsFinset hcycle
  have htag (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
      (step state).val.2 = !state.val.2 := by
    exact alternatingStep_tag edges first second hfirst hsecond state.val
  apply Finset.card_bij (fun state _ => step state)
  · intro state hstate
    have hs := (Finset.mem_filter.mp hstate).1
    have ht := (Finset.mem_filter.mp hstate).2
    apply Finset.mem_filter.mpr
    refine ⟨hcycles.apply_mem_iff.mpr hs, ?_⟩
    rw [htag, ht]
    rfl
  · intro a _ b _ h
    exact step.injective h
  · intro target htarget
    have hs := (Finset.mem_filter.mp htarget).1
    have ht := (Finset.mem_filter.mp htarget).2
    let source := step.symm target
    have hsourceSupport : source ∈ cycle.supportFinset := by
      apply hcycles.apply_mem_iff.mp
      simpa [source] using hs
    have hsourceTag : source.val.2 = false := by
      have h := htag source
      have hstep : step source = target := step.apply_symm_apply target
      rw [hstep, ht] at h
      cases hbit : source.val.2 with
      | false => rfl
      | true => simp [hbit] at h
    refine ⟨source, Finset.mem_filter.mpr
      ⟨hsourceSupport, hsourceTag⟩, ?_⟩
    exact step.apply_symm_apply target

/-- The full support cardinality is twice the number of steps from the
first matching. This strengthens bare evenness with a concrete half. -/
theorem alternatingDifference_factor_card_eq_two_mul_first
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
    cycle.supportFinset.card =
      2 * (cycle.supportFinset.filter (fun state => state.val.2 = false)).card := by
  classical
  have hbalance := alternatingDifference_factor_tag_balance
    edges first second hfirst hsecond cycle hcycle
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := cycle.supportFinset) (p := fun state => state.val.2 = false)
  have htrue :
      cycle.supportFinset.filter (fun state => state.val.2 ≠ false) =
        cycle.supportFinset.filter (fun state => state.val.2 = true) := by
    ext state
    cases state.val.2 <;> simp
  rw [htrue, ← hbalance] at hpartition
  omega

end
end SymPlGH.Algorithm.Pfaffian
