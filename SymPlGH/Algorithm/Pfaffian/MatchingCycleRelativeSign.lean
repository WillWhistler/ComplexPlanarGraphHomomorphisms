module

public import SymPlGH.Algorithm.Pfaffian.MatchingPerfectFlip

/-!
# Intrinsic sign of one alternating-cycle flip

The local Pfaffian pair-slot calculation can be stated using only the
actual ordered alternating walk. Its sign ratio is minus the product of
the edge-direction signs along the first and second matching edges of
that cycle. No auxiliary matching representation appears in the result.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Product of oriented edge signs along the two colours of one ordered
alternating factor. -/
def alternatingFactorDirectionProduct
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
    (hcard : cycle.supportFinset.card = 2 * k) : ℤ :=
  (∏ i : Fin k,
    directionSign
      (edges (alternatingFactorFirstChoice edges first second
        hfirst hsecond cycle hcycle state hstate hcard i))
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockFirst i)).val.1
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val.1) *
  (∏ i : Fin k,
    directionSign
      (edges (alternatingFactorSecondChoice edges first second
        hfirst hsecond cycle hcycle state hstate hcard i))
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard (blockSecond i)).val.1
      (alternatingFactorPosition edges first second hfirst hsecond
        cycle hcycle state hstate hcard
          (blockFirst (finRotate k i))).val.1)

/-- The intrinsic sign product of a perfect matching and its flip on a
single actual alternating factor is the negative traversal-direction
product. The result refers to the labelled edge set of the flip, not to
the arbitrary ordered representation used in its proof. -/
theorem matchingSetSign_alternatingFactor_flip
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
    matchingSetSign edges first hfirst *
      matchingSetSign edges
        (first ∆ alternatingFactorEdges edges first second
          hfirst hsecond cycle)
        (alternatingFactor_flip_perfect edges first second
          hfirst hsecond cycle hcycle) =
      -alternatingFactorDirectionProduct edges first second
        hfirst hsecond cycle hcycle state hstate hcard := by
  obtain ⟨representation, hprefix, hnew⟩ :=
    alternatingFactor_has_localReplacement edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart
  let σ := representation.val.1
  let oldChoice := representation.val.2
  let newChoice := localCycleReplacementChoice oldChoice
    (alternatingFactorSecondChoice edges first second
      hfirst hsecond cycle hcycle state hstate hcard)
  have hfrontImage :
      Finset.univ.image (fun i : Fin k => oldChoice (Fin.castAdd r i)) =
      Finset.univ.image
        (alternatingFactorFirstChoice edges first second hfirst hsecond
          cycle hcycle state hstate hcard) := by
    apply Finset.image_congr
    intro i _
    exact (hprefix i).1
  have hselected : selectedEdges newChoice =
      first ∆ alternatingFactorEdges edges first second
        hfirst hsecond cycle := by
    have hreplacement := selectedEdges_localCycleReplacement oldChoice
      (alternatingFactorSecondChoice edges first second
        hfirst hsecond cycle hcycle state hstate hcard)
      (matchingChoice_injective edges σ oldChoice representation.property.1)
    rw [hfrontImage,
      alternatingFactorFirstChoice_image edges first second
        hfirst hsecond cycle hcycle state hstate hcard hstart,
      alternatingFactorSecondChoice_image edges first second
        hfirst hsecond cycle hcycle state hstate hcard hstart] at hreplacement
    rw [representation.property.2] at hreplacement
    exact hreplacement.trans
      (selectedEdges_replace_subset_symmDiff first second
        (alternatingFactorEdges edges first second hfirst hsecond cycle)
        (alternatingFactorEdges_subset_symmDiff
          edges first second hfirst hsecond cycle))
  have hfirstDir :
      frontPairDirectionProduct k r e edges σ oldChoice =
      ∏ i : Fin k,
        directionSign
          (edges (alternatingFactorFirstChoice edges first second
            hfirst hsecond cycle hcycle state hstate hcard i))
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard (blockFirst i)).val.1
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard (blockSecond i)).val.1 := by
    unfold frontPairDirectionProduct
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [oldChoice, σ]
    rw [(hprefix i).1, (hprefix i).2.1, (hprefix i).2.2]
  have hsecondDir :
      frontPairDirectionProduct k r e edges
          (σ * frontCycleRotation k r) newChoice =
      ∏ i : Fin k,
        directionSign
          (edges (alternatingFactorSecondChoice edges first second
            hfirst hsecond cycle hcycle state hstate hcard i))
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard (blockSecond i)).val.1
          (alternatingFactorPosition edges first second hfirst hsecond
            cycle hcycle state hstate hcard
              (blockFirst (finRotate k i))).val.1 := by
    unfold frontPairDirectionProduct
    apply Finset.prod_congr rfl
    intro i _
    simp only [newChoice, localCycleReplacementChoice_front,
      Equiv.Perm.mul_apply, frontCycleRotation_front_first,
      frontCycleRotation_front_second]
    rw [(hprefix i).2.2, (hprefix (finRotate k i)).2.1]
  have hk : 0 < k := by
    have hpositive := (alternatingDifference_factor_even_card
      edges first second hfirst hsecond cycle hcycle).1
    omega
  have hsign := matchingSetSign_frontCycle_cancel_tail edges σ
    oldChoice newChoice representation.property.1 hnew hk
    (by intro i; simp [newChoice])
  simpa only [oldChoice, representation.property.2, hselected,
    hfirstDir, hsecondDir, alternatingFactorDirectionProduct,
    neg_mul] using hsign

/-- The same traversal-sign identity for a factor in a graph of any
even vertex count. The unused vertex pairs are inferred rather than
supplied as a parameter. -/
theorem matchingSetSign_alternatingFactor_flip_anySize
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
    (hstart : state.val.2 = false) :
    matchingSetSign edges first hfirst *
      matchingSetSign edges
        (first ∆ alternatingFactorEdges edges first second
          hfirst hsecond cycle)
        (alternatingFactor_flip_perfect edges first second
          hfirst hsecond cycle hcycle) =
      -alternatingFactorDirectionProduct edges first second
        hfirst hsecond cycle hcycle state hstate hcard := by
  have hk : k ≤ m := alternatingFactor_pairCount_le
    edges first second hfirst hsecond cycle hcycle state hstate hcard
  obtain ⟨r, hm⟩ := Nat.exists_eq_add_of_le hk
  subst m
  exact matchingSetSign_alternatingFactor_flip edges first second
    hfirst hsecond cycle hcycle state hstate hcard hstart

end
end SymPlGH.Algorithm.Pfaffian
