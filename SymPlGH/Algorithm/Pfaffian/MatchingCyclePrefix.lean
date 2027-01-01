module

public import SymPlGH.Algorithm.Pfaffian.MatchingPrefixEnumeration
public import SymPlGH.Algorithm.Pfaffian.MatchingCycleIndexedWalk
public import SymPlGH.Algorithm.Pfaffian.MatchingSpanningCycleOrdering

/-!
# An alternating cycle as a prefix of a matching representation

The even positions of a false-started alternating factor give an
injective list of labels from the first perfect matching. The factor
has at most all graph vertices, so this list can occupy the first pair
slots of a full ordered matching representation. The endpoint order of
those slots is handled separately.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {K : Type} {m e k : ℕ}
variable (edges : Fin e → Edge K (2 * m))
variable (first second : Finset (Fin e))
variable (hfirst : IsPerfectSelection edges first)
variable (hsecond : IsPerfectSelection edges second)

/-- The vertex state at a position of a cycle with `2*k` states. -/
def alternatingFactorPosition
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin (2 * k)) :
    {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1} :=
  (alternatingFactorList edges first second hfirst hsecond cycle state).get
    ⟨i.val, by
      have hlen := (alternatingFactorList_length edges first second
        hfirst hsecond cycle hcycle state hstate).1
      rw [hlen, hcard]
      exact i.isLt⟩

/-- Indexing an alternating factor is injective. -/
theorem alternatingFactorPosition_injective
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k) :
    Function.Injective (alternatingFactorPosition edges first second
      hfirst hsecond cycle hcycle state hstate hcard) := by
  intro i j heq
  let list := alternatingFactorList edges first second hfirst hsecond cycle state
  have hlen : list.length = 2 * k :=
    (alternatingFactorList_length edges first second
      hfirst hsecond cycle hcycle state hstate).1.trans hcard
  change list.get ⟨i.val, hlen.symm ▸ i.isLt⟩ =
    list.get ⟨j.val, hlen.symm ▸ j.isLt⟩ at heq
  have hget := (Equiv.Perm.nodup_toList cycle state).injective_get heq
  have hval : i.val = j.val :=
    congrArg (fun x : Fin list.length => x.val) hget
  exact Fin.ext hval

/-- Every indexed position belongs to its cycle factor's support. -/
theorem alternatingFactorPosition_mem_support
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin (2 * k)) :
    alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard i ∈ cycle.supportFinset := by
  apply alternatingFactorList_mem_support edges first second
    hfirst hsecond cycle state
  exact List.get_mem ..

/-- Rotating the index advances the tagged factor by exactly one
application of its cycle permutation. -/
theorem alternatingFactorPosition_next_eq_cycle
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin (2 * k)) :
    alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (finRotate (2 * k) i) =
      cycle (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard i) := by
  let list := alternatingFactorList edges first second hfirst hsecond cycle state
  have hlen : list.length = 2 * k :=
    (alternatingFactorList_length edges first second
      hfirst hsecond cycle hcycle state hstate).1.trans hcard
  have hi : i.val < list.length := hlen.symm ▸ i.isLt
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hrot : (finRotate (2 * k) i).val = (i.val + 1) % (2 * k) := by
    rw [finRotate_apply]
    simp [Fin.add_def]
  have hnext := List.next_getElem list
    (Equiv.Perm.nodup_toList cycle state) i.val hi
  have happly := Equiv.Perm.next_toList_eq_apply
    cycle state (list[i.val]) (List.get_mem ..)
  have hmod : (i.val + 1) % list.length < list.length :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  have hmain : list.get ⟨(i.val + 1) % list.length, hmod⟩ =
      cycle (list.get ⟨i.val, hi⟩) := hnext.symm.trans happly
  simpa only [alternatingFactorPosition, List.get_eq_getElem,
    hrot, ← hlen] using hmain

/-- The labelled edge at the `i`-th even position of the cycle. -/
def alternatingFactorFirstChoice
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin k) : Fin e :=
  alternatingEdge edges first second hfirst hsecond
    (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (blockFirst i)).val

/-- The labelled edge at the `i`-th odd position of the cycle. -/
def alternatingFactorSecondChoice
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin k) : Fin e :=
  alternatingEdge edges first second hfirst hsecond
    (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (blockSecond i)).val

/-- The first-cycle edge labels are pairwise distinct, even when the
graph has parallel edges. -/
theorem alternatingFactorFirstChoice_injective
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k) :
    Function.Injective (alternatingFactorFirstChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard) := by
  intro i j heq
  have hsame := (alternatingEdge_injective_on_factor
    edges first second hfirst hsecond cycle hcycle)
    (alternatingFactorPosition_mem_support edges first second
      hfirst hsecond cycle hcycle state hstate hcard (blockFirst i))
    (alternatingFactorPosition_mem_support edges first second
      hfirst hsecond cycle hcycle state hstate hcard (blockFirst j)) heq
  exact blockFirst_injective
    ((alternatingFactorPosition_injective edges first second
      hfirst hsecond cycle hcycle state hstate hcard) hsame)

/-- The second-cycle edge labels are pairwise distinct. -/
theorem alternatingFactorSecondChoice_injective
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k) :
    Function.Injective (alternatingFactorSecondChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard) := by
  intro i j heq
  have hsame := (alternatingEdge_injective_on_factor
    edges first second hfirst hsecond cycle hcycle)
    (alternatingFactorPosition_mem_support edges first second
      hfirst hsecond cycle hcycle state hstate hcard (blockSecond i))
    (alternatingFactorPosition_mem_support edges first second
      hfirst hsecond cycle hcycle state hstate hcard (blockSecond j)) heq
  exact blockSecond_injective
    ((alternatingFactorPosition_injective edges first second
      hfirst hsecond cycle hcycle state hstate hcard) hsame)

/-- The number of first-matching edges on a factor does not exceed the
number of pairs in a perfect matching of the whole graph. -/
theorem alternatingFactor_pairCount_le
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k) : k ≤ m := by
  have hlen := (alternatingFactorList_length edges first second
    hfirst hsecond cycle hcycle state hstate).1.trans hcard
  have hbound := (alternatingFactorList_vertices_nodup edges first second
    hfirst hsecond cycle hcycle state).length_le_card
  simp only [List.length_map, Fintype.card_fin] at hbound
  omega

/-- The even-position edge of a false-started factor is selected by
the first matching. -/
theorem alternatingFactorFirstChoice_mem_first
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false)
    (i : Fin k) :
    alternatingFactorFirstChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard i ∈ first := by
  unfold alternatingFactorFirstChoice
  apply (alternatingEdge_mem_first_iff_tag_false
    edges first second hfirst hsecond _).mpr
  let list := alternatingFactorList edges first second hfirst hsecond cycle state
  have hlen : list.length = 2 * k :=
    (alternatingFactorList_length edges first second
      hfirst hsecond cycle hcycle state hstate).1.trans hcard
  have hi : (blockFirst i).val < list.length := hlen.symm ▸ (blockFirst i).isLt
  have htag := alternatingFactorList_even_tag edges first second
    hfirst hsecond cycle hcycle state hstate
    ⟨(blockFirst i).val, hi⟩
    (show Even (blockFirst i).val from ⟨i.val, by simp [blockFirst]; omega⟩)
  exact (show (list.get ⟨(blockFirst i).val, hi⟩).val.2 =
      state.val.2 from htag).trans hstart

/-- The odd-position edge of a false-started factor is selected by
the second matching. -/
theorem alternatingFactorSecondChoice_mem_second
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false)
    (i : Fin k) :
    alternatingFactorSecondChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard i ∈ second := by
  unfold alternatingFactorSecondChoice
  apply (alternatingEdge_mem_second_iff_tag_true
    edges first second hfirst hsecond _).mpr
  let list := alternatingFactorList edges first second hfirst hsecond cycle state
  have hlen : list.length = 2 * k :=
    (alternatingFactorList_length edges first second
      hfirst hsecond cycle hcycle state hstate).1.trans hcard
  have hi : (blockSecond i).val < list.length := hlen.symm ▸ (blockSecond i).isLt
  have htag := alternatingFactorList_odd_tag edges first second
    hfirst hsecond cycle hcycle state hstate
    ⟨(blockSecond i).val, hi⟩
    (show Odd (blockSecond i).val from ⟨i.val, rfl⟩)
  exact (show (list.get ⟨(blockSecond i).val, hi⟩).val.2 =
      !state.val.2 from htag).trans (by simp [hstart])

/-- The next position in a factor crosses the labelled edge at the
current state, including the closing step. -/
theorem alternatingFactorPosition_next_vertex
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin (2 * k)) :
    (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (finRotate (2 * k) i)).val.1 =
      Edge.otherEndpoint
        (edges (alternatingEdge edges first second hfirst hsecond
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard i).val))
        (alternatingFactorPosition edges first second hfirst hsecond
          cycle hcycle state hstate hcard i).val.1 := by
  let list := alternatingFactorList edges first second hfirst hsecond cycle state
  have hlen : list.length = 2 * k :=
    (alternatingFactorList_length edges first second
      hfirst hsecond cycle hcycle state hstate).1.trans hcard
  have hi : i.val < list.length := hlen.symm ▸ i.isLt
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hrot : (finRotate (2 * k) i).val = (i.val + 1) % (2 * k) := by
    rw [finRotate_apply]
    simp [Fin.add_def]
  have hnext := alternatingFactorList_getElem_next_vertex
    edges first second hfirst hsecond cycle hcycle state ⟨i.val, hi⟩
  simpa only [alternatingFactorPosition, List.get_eq_getElem,
    hrot, ← hlen] using hnext

/-- Each prescribed first-matching edge joins consecutive vertices of
the factor traversal. -/
theorem alternatingFactorFirstChoice_fits
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin k) :
    (edges (alternatingFactorFirstChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard i)).Fits
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockFirst i)).val.1
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val.1 := by
  have hfits := Edge.fits_otherEndpoint
    (edges (alternatingFactorFirstChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard i))
    (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (blockFirst i)).val.1
    (alternatingEdge_incident_start edges first second hfirst hsecond
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockFirst i)).val)
  unfold alternatingFactorFirstChoice at hfits
  rw [← alternatingFactorPosition_next_vertex edges first second
    hfirst hsecond cycle hcycle state hstate hcard (blockFirst i),
    finRotate_blockFirst] at hfits
  simpa only [alternatingFactorFirstChoice] using hfits

/-- Each prescribed second-matching edge joins the next cyclic pair,
starting at an odd position. -/
theorem alternatingFactorSecondChoice_fits
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (i : Fin k) :
    (edges (alternatingFactorSecondChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard i)).Fits
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val.1
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockFirst (finRotate k i))).val.1 := by
  have hfits := Edge.fits_otherEndpoint
    (edges (alternatingFactorSecondChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard i))
    (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (blockSecond i)).val.1
    (alternatingEdge_incident_start edges first second hfirst hsecond
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val)
  unfold alternatingFactorSecondChoice at hfits
  rw [← alternatingFactorPosition_next_vertex edges first second
    hfirst hsecond cycle hcycle state hstate hcard (blockSecond i),
    finRotate_blockSecond] at hfits
  simpa only [alternatingFactorSecondChoice] using hfits

/-- The cycle edges can occupy the front pairs with their endpoint
order matching the actual cyclic traversal. The remaining pairs still
represent the unchanged part of the first perfect matching. -/
theorem alternatingFactor_has_oriented_firstRepresentation_prefix
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false) :
    ∃ representation : OrderedRepresentation edges first,
      ∀ i : Fin k,
        let slot := Fin.castLE (alternatingFactor_pairCount_le
          edges first second hfirst hsecond cycle hcycle state hstate hcard) i
        representation.val.2 slot =
            alternatingFactorFirstChoice edges first second hfirst hsecond
              cycle hcycle state hstate hcard i ∧
          representation.val.1 (blockFirst slot) =
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockFirst i)).val.1 ∧
          representation.val.1 (blockSecond slot) =
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockSecond i)).val.1 := by
  exact perfectSelection_has_orientedRepresentation_prefix
    edges first hfirst
    (alternatingFactor_pairCount_le edges first second hfirst hsecond
      cycle hcycle state hstate hcard)
    (alternatingFactorFirstChoice edges first second hfirst hsecond
      cycle hcycle state hstate hcard)
    (alternatingFactorFirstChoice_mem_first edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart)
    (alternatingFactorFirstChoice_injective edges first second
      hfirst hsecond cycle hcycle state hstate hcard)
    (fun i => (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (blockFirst i)).val.1)
    (fun i => (alternatingFactorPosition edges first second hfirst hsecond
      cycle hcycle state hstate hcard (blockSecond i)).val.1)
    (alternatingFactorFirstChoice_fits edges first second hfirst hsecond
      cycle hcycle state hstate hcard)

/-- The even-position labels are exactly this geometric factor's
first-matching edges. -/
theorem alternatingFactorFirstChoice_image
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false) :
    Finset.univ.image (alternatingFactorFirstChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard) =
      (alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ first) := by
  apply Finset.eq_of_subset_of_card_le
  · intro row hrow
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hrow
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr
        ⟨alternatingFactorPosition edges first second hfirst hsecond
          cycle hcycle state hstate hcard (blockFirst i),
          alternatingFactorPosition_mem_support edges first second
            hfirst hsecond cycle hcycle state hstate hcard (blockFirst i),
          rfl⟩
    · exact alternatingFactorFirstChoice_mem_first edges first second
        hfirst hsecond cycle hcycle state hstate hcard hstart i
  · have himage :
        (Finset.univ.image (alternatingFactorFirstChoice edges first second
          hfirst hsecond cycle hcycle state hstate hcard)).card = k := by
      rw [Finset.card_image_iff.mpr (fun _ _ _ _ hij =>
        alternatingFactorFirstChoice_injective edges first second
          hfirst hsecond cycle hcycle state hstate hcard hij)]
      simp
    have hfactor := alternatingFactorEdges_card_eq_support
      edges first second hfirst hsecond cycle hcycle
    have htwice := alternatingFactorEdges_card_eq_two_mul_first
      edges first second hfirst hsecond cycle hcycle
    omega

/-- The odd-position labels are exactly this geometric factor's
second-matching edges. -/
theorem alternatingFactorSecondChoice_image
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false) :
    Finset.univ.image (alternatingFactorSecondChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard) =
      (alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ second) := by
  apply Finset.eq_of_subset_of_card_le
  · intro row hrow
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hrow
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr
        ⟨alternatingFactorPosition edges first second hfirst hsecond
          cycle hcycle state hstate hcard (blockSecond i),
          alternatingFactorPosition_mem_support edges first second
            hfirst hsecond cycle hcycle state hstate hcard (blockSecond i),
          rfl⟩
    · exact alternatingFactorSecondChoice_mem_second edges first second
        hfirst hsecond cycle hcycle state hstate hcard hstart i
  · have himage :
        (Finset.univ.image (alternatingFactorSecondChoice edges first second
          hfirst hsecond cycle hcycle state hstate hcard)).card = k := by
      rw [Finset.card_image_iff.mpr (fun _ _ _ _ hij =>
        alternatingFactorSecondChoice_injective edges first second
          hfirst hsecond cycle hcycle state hstate hcard hij)]
      simp
    have hfactor := alternatingFactorEdges_card_eq_support
      edges first second hfirst hsecond cycle hcycle
    have hbalanced := alternatingFactorEdges_balanced
      edges first second hfirst hsecond cycle hcycle
    have htwice := alternatingFactorEdges_card_eq_two_mul_first
      edges first second hfirst hsecond cycle hcycle
    omega

end
end SymPlGH.Algorithm.Pfaffian
