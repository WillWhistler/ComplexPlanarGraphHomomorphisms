module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleRelativeSign

/-!
# Reorienting the direction product of one alternating factor

The ordered walk and labelled edge choices may be held fixed while the
graph edge orientations change. Reversing a set of edges multiplies
the walk's direction product by the orientation character of exactly
the factor's labelled edge set.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Within a subset of a matching symmetric difference, the first and
second matching colours partition the labelled edge set. Orientation
characters therefore multiply over the two colours. -/
theorem orientationCharacter_partition_symmDiff
    {e : ℕ} (flip : Fin e → Bool)
    (first second cycleEdges : Finset (Fin e))
    (hcycle : cycleEdges ⊆ first ∆ second) :
    orientationCharacter flip cycleEdges =
      orientationCharacter flip
          (cycleEdges.filter (fun row => row ∈ first)) *
        orientationCharacter flip
          (cycleEdges.filter (fun row => row ∈ second)) := by
  let firstPart := cycleEdges.filter (fun row => row ∈ first)
  let secondPart := cycleEdges.filter (fun row => row ∈ second)
  have hdisjoint : Disjoint firstPart secondPart := by
    apply Finset.disjoint_left.mpr
    intro row hfirstRow hsecondRow
    have hmem := (Finset.mem_filter.mp hfirstRow).1
    have hfirst := (Finset.mem_filter.mp hfirstRow).2
    have hsecond := (Finset.mem_filter.mp hsecondRow).2
    have hdiff := Finset.mem_symmDiff.mp (hcycle hmem)
    rcases hdiff with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hsecond
    · exact hnot hfirst
  have hunion : firstPart ∪ secondPart = cycleEdges := by
    ext row
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro h
      rcases Finset.mem_symmDiff.mp (hcycle h) with hfirst | hsecond
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨h, hfirst.1⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨h, hsecond.1⟩))
  conv_lhs => rw [← hunion]
  unfold orientationCharacter
  rw [Finset.prod_union hdisjoint]

/-- For a fixed alternating traversal, reorienting graph edges changes
its direction product by the orientation character of its labelled
edge set. The traversal is the one defined by the original graph, so
no transport of permutation factors is needed. -/
theorem alternatingFactorDirectionProduct_reorient
    {K : Type} {m e k : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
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
    (flip : Fin e → Bool) :
    let firstChoice := alternatingFactorFirstChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard
    let secondChoice := alternatingFactorSecondChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard
    let position := alternatingFactorPosition edges first second
      hfirst hsecond cycle hcycle state hstate hcard
    (∏ i : Fin k,
      directionSign (reorientEdges edges flip (firstChoice i))
        (position (blockFirst i)).val.1
        (position (blockSecond i)).val.1) *
    (∏ i : Fin k,
      directionSign (reorientEdges edges flip (secondChoice i))
        (position (blockSecond i)).val.1
        (position (blockFirst (finRotate k i))).val.1) =
      orientationCharacter flip
          (alternatingFactorEdges edges first second hfirst hsecond cycle) *
        alternatingFactorDirectionProduct edges first second
          hfirst hsecond cycle hcycle state hstate hcard := by
  dsimp only
  let firstChoice := alternatingFactorFirstChoice edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  let secondChoice := alternatingFactorSecondChoice edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  have hfirstReorient (i : Fin k) :=
    directionSign_reorient_of_fits edges flip (firstChoice i)
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockFirst i)).val.1
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val.1
      (alternatingFactorFirstChoice_fits edges first second hfirst hsecond
        cycle hcycle state hstate hcard i)
  have hsecondReorient (i : Fin k) :=
    directionSign_reorient_of_fits edges flip (secondChoice i)
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val.1
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard
          (blockFirst (finRotate k i))).val.1
      (alternatingFactorSecondChoice_fits edges first second hfirst hsecond
        cycle hcycle state hstate hcard i)
  have hfirstFactor :
      (∏ i : Fin k, if flip (firstChoice i) then -1 else 1 : ℤ) =
        orientationCharacter flip
          ((alternatingFactorEdges edges first second
            hfirst hsecond cycle).filter (fun row => row ∈ first)) := by
    rw [← alternatingFactorFirstChoice_image edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart]
    unfold orientationCharacter
    rw [Finset.prod_image]
    exact fun i _ j _ hij => alternatingFactorFirstChoice_injective
      edges first second hfirst hsecond cycle hcycle state hstate hcard hij
  have hsecondFactor :
      (∏ i : Fin k, if flip (secondChoice i) then -1 else 1 : ℤ) =
        orientationCharacter flip
          ((alternatingFactorEdges edges first second
            hfirst hsecond cycle).filter (fun row => row ∈ second)) := by
    rw [← alternatingFactorSecondChoice_image edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart]
    unfold orientationCharacter
    rw [Finset.prod_image]
    exact fun i _ j _ hij => alternatingFactorSecondChoice_injective
      edges first second hfirst hsecond cycle hcycle state hstate hcard hij
  have hfirstProduct :
      (∏ i : Fin k,
        directionSign (reorientEdges edges flip (firstChoice i))
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard (blockFirst i)).val.1
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard (blockSecond i)).val.1) =
      ∏ i : Fin k,
        (if flip (firstChoice i) then -1 else 1 : ℤ) *
          directionSign (edges (firstChoice i))
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockFirst i)).val.1
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockSecond i)).val.1 := by
    apply Finset.prod_congr rfl
    intro i _
    exact hfirstReorient i
  have hsecondProduct :
      (∏ i : Fin k,
        directionSign (reorientEdges edges flip (secondChoice i))
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard (blockSecond i)).val.1
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard
              (blockFirst (finRotate k i))).val.1) =
      ∏ i : Fin k,
        (if flip (secondChoice i) then -1 else 1 : ℤ) *
          directionSign (edges (secondChoice i))
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockSecond i)).val.1
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard
                (blockFirst (finRotate k i))).val.1 := by
    apply Finset.prod_congr rfl
    intro i _
    exact hsecondReorient i
  rw [hfirstProduct, hsecondProduct]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    hfirstFactor, hsecondFactor]
  rw [alternatingFactorDirectionProduct,
    orientationCharacter_partition_symmDiff flip first second
      (alternatingFactorEdges edges first second hfirst hsecond cycle)
      (alternatingFactorEdges_subset_symmDiff
        edges first second hfirst hsecond cycle)]
  ring

end
end SymPlGH.Algorithm.Pfaffian
