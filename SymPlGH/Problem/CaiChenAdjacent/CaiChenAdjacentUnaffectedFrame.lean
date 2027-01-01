module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentInitialRowsPersist

/-!
# Common-prefix frame pairs away from an adjacent swap

At coordinates other than the adjacent pair, the original source
frame's common-prefix witnesses survive the physical row swap and
the append-only group driver. The relevant prefix transport is
proved directly for an adjacent transposition.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- An adjacent coordinate swap fixes every other coordinate. -/
theorem swapTuple_at_unaffected
    {n : ℕ} {D : Type*}
    (left right index : Fin n)
    (hleft : index ≠ left)
    (hright : index ≠ right)
    (tuple : Fin n → D) :
    swapTuple left right tuple index = tuple index := by
  simp [swapTuple,
    Equiv.swap_apply_of_ne_of_ne hleft hright]

/-- An adjacent swap preserves equality of prefixes ending at an
unaffected coordinate. When the endpoint lies after the swapped
pair, both exchanged coordinates are still inside the prefix. -/
theorem swapTuple_prefix_at_unaffected
    {n : ℕ} {D : Type*}
    (left right index : Fin n)
    (hnext : right.val = left.val + 1)
    (hleft : index ≠ left)
    (hright : index ≠ right)
    (first second : Fin n → D)
    (hprefix : ∀ earlier : Fin n,
      earlier < index → first earlier = second earlier) :
    ∀ earlier : Fin n, earlier < index →
      swapTuple left right first earlier =
        swapTuple left right second earlier := by
  have hposition : index < left ∨ right < index := by
    by_cases hbefore : index.val < left.val
    · exact Or.inl (Fin.lt_def.mpr hbefore)
    · right
      apply Fin.lt_def.mpr
      have hneLeft : index.val ≠ left.val := by
        intro heq
        exact hleft (Fin.ext heq)
      have hneRight : index.val ≠ right.val := by
        intro heq
        exact hright (Fin.ext heq)
      omega
  intro earlier hearier
  rcases hposition with hbefore | hafter
  · have hearierLeft : earlier < left := by
      exact lt_trans hearier hbefore
    rw [swapTuple_before_left left right hnext
      first earlier hearierLeft,
      swapTuple_before_left left right hnext
        second earlier hearierLeft]
    exact hprefix earlier hearier
  · by_cases hEarlierLeft : earlier = left
    · subst earlier
      rw [swapTuple_left, swapTuple_left]
      exact hprefix right hafter
    · by_cases hEarlierRight : earlier = right
      · subst earlier
        rw [swapTuple_right, swapTuple_right]
        exact hprefix left (lt_trans
          (Fin.lt_def.mpr (by omega)) hafter)
      · rw [swapTuple_at_unaffected left right
          earlier hEarlierLeft hEarlierRight first,
          swapTuple_at_unaffected left right
            earlier hEarlierLeft hEarlierRight second]
        exact hprefix earlier hearier

/-- The source frame's old-order common-prefix pair, physically
swapped and retained, covers a new-order pair at any unaffected
coordinate. This needs no group-closure argument. -/
theorem adjacentGroupDriverObservedProgram_unaffected_pair
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right index : Fin n)
    (hnext : right.val = left.val + 1)
    (hleft : index ≠ left)
    (hright : index ≠ right)
    (binary : Bool)
    (firstValue secondValue : Fin d)
    (hpair : CoPrefixAt
      (SwappedRelation relation left right)
      index firstValue secondValue) :
    AdjacentFramePairAt
      ((adjacentGroupDriverObservedProgram d default
        operation binary).run
          ((markers, rows), left.val)).2.2
      index firstValue secondValue := by
  obtain ⟨first, second, hfirst, hsecond,
    hvalueFirst, hvalueSecond, hprefix⟩ := hpair
  let sourceFirst := swapTuple left right first
  let sourceSecond := swapTuple left right second
  have hsourcePrefix : ∀ earlier : Fin n,
      earlier < index →
      sourceFirst earlier = sourceSecond earlier :=
    swapTuple_prefix_at_unaffected left right index
      hnext hleft hright first second hprefix
  obtain ⟨sourceWitnessFirst, sourceWitnessSecond,
    hrowFirst, hrowSecond, hsourceValueFirst,
    hsourceValueSecond, hsourceShared⟩ :=
      hframe.commonPrefix index sourceFirst
        sourceSecond hfirst hsecond hsourcePrefix
  refine ⟨swapTuple left right sourceWitnessFirst,
    swapTuple left right sourceWitnessSecond,
    adjacentGroupDriverObservedProgram_retains_source
      default operation binary markers rows
      left right hnext sourceWitnessFirst hrowFirst,
    adjacentGroupDriverObservedProgram_retains_source
      default operation binary markers rows
      left right hnext sourceWitnessSecond hrowSecond,
    ?_, ?_, ?_⟩
  · rw [swapTuple_at_unaffected left right index
      hleft hright sourceWitnessFirst,
      hsourceValueFirst]
    change swapTuple left right first index = firstValue
    rw [swapTuple_at_unaffected left right index
      hleft hright first]
    exact hvalueFirst
  · rw [swapTuple_at_unaffected left right index
      hleft hright sourceWitnessSecond,
      hsourceValueSecond]
    change swapTuple left right second index = secondValue
    rw [swapTuple_at_unaffected left right index
      hleft hright second]
    exact hvalueSecond
  · exact swapTuple_prefix_at_unaffected left right
      index hnext hleft hright sourceWitnessFirst
        sourceWitnessSecond hsourceShared

end SymPlGH.Problem.CaiChen
