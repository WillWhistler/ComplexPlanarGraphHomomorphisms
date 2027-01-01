module

public import SymPlGH.Algorithm.Pfaffian.MatchingLocalCycleSign
public import SymPlGH.Algorithm.Pfaffian.MatchingCyclePrefix

/-!
# Replacing one alternating cycle in a perfect matching

A local cycle rotation changes the first `k` pair slots and fixes the
remaining `r` slots. Given edges fitting the shifted front pairs, the
new choice is again a perfect matching. This is the algebraic operation
used to flip one cycle while other differing cycles remain unchanged.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

/-- Use `front` on the first `k` slots and preserve the old choice on
the remaining `r` slots. -/
def localCycleReplacementChoice
    {k r e : ℕ}
    (firstChoice : Fin (k + r) → Fin e)
    (front : Fin k → Fin e) : Fin (k + r) → Fin e :=
  Fin.addCases front (fun j => firstChoice (Fin.natAdd k j))

/-- The local cycle replacement takes the new front choice on the front indices. -/
@[simp] theorem localCycleReplacementChoice_front
    {k r e : ℕ}
    (firstChoice : Fin (k + r) → Fin e)
    (front : Fin k → Fin e) (i : Fin k) :
    localCycleReplacementChoice firstChoice front (Fin.castAdd r i) =
      front i := by simp [localCycleReplacementChoice]

/-- The local cycle replacement keeps the original choice on the tail positions. -/
@[simp] theorem localCycleReplacementChoice_tail
    {k r e : ℕ}
    (firstChoice : Fin (k + r) → Fin e)
    (front : Fin k → Fin e) (i : Fin r) :
    localCycleReplacementChoice firstChoice front (Fin.natAdd k i) =
      firstChoice (Fin.natAdd k i) := by simp [localCycleReplacementChoice]

/-- Replacing the front pair slots removes exactly their old labelled
edges and adds the new front labels. Injectivity of the old matching
choice prevents an old front label from also occurring in the tail. -/
theorem selectedEdges_localCycleReplacement
    {k r e : ℕ}
    (firstChoice : Fin (k + r) → Fin e)
    (front : Fin k → Fin e)
    (hinj : Function.Injective firstChoice) :
    selectedEdges (localCycleReplacementChoice firstChoice front) =
      (selectedEdges firstChoice \
        Finset.univ.image (fun i : Fin k => firstChoice (Fin.castAdd r i))) ∪
        Finset.univ.image front := by
  ext row
  constructor
  · intro hrow
    obtain ⟨slot, _, hrow⟩ := Finset.mem_image.mp hrow
    induction slot using Fin.addCases with
    | left i =>
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
          simpa using hrow⟩
    | right i =>
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_sdiff.mpr
        constructor
        · exact Finset.mem_image.mpr
            ⟨Fin.natAdd k i, Finset.mem_univ _, by simpa using hrow⟩
        · intro hfront
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfront
          have hslots : Fin.natAdd k i = Fin.castAdd r j :=
            hinj (by simpa using hrow.trans hj.symm)
          have hvals := congrArg Fin.val hslots
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hvals
          omega
  · intro hrow
    rcases Finset.mem_union.mp hrow with hold | hnew
    · obtain ⟨hold, hnotFront⟩ := Finset.mem_sdiff.mp hold
      obtain ⟨slot, _, hrow⟩ := Finset.mem_image.mp hold
      induction slot using Fin.addCases with
      | left i =>
          exfalso
          apply hnotFront
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hrow⟩
      | right i =>
          exact Finset.mem_image.mpr
            ⟨Fin.natAdd k i, Finset.mem_univ _, by simpa using hrow⟩
    · obtain ⟨i, _, hrow⟩ := Finset.mem_image.mp hnew
      exact Finset.mem_image.mpr
        ⟨Fin.castAdd r i, Finset.mem_univ _, by simpa using hrow⟩

/-- A shifted edge on each front pair and the original edges on the
tail give a valid matching after the local rotation. -/
theorem localCycleReplacementChoice_fits
    {K : Type} {k r e : ℕ}
    (edges : Fin e → Edge K (2 * (k + r)))
    (σ : Equiv.Perm (Fin (2 * (k + r))))
    (firstChoice : Fin (k + r) → Fin e)
    (front : Fin k → Fin e)
    (hfirst : IsMatchingChoice edges σ firstChoice)
    (hfront : ∀ i : Fin k,
      (edges (front i)).Fits
        (σ (blockSecond (Fin.castAdd r i)))
        (σ (blockFirst (Fin.castAdd r (finRotate k i))))) :
    IsMatchingChoice edges (σ * frontCycleRotation k r)
      (localCycleReplacementChoice firstChoice front) := by
  intro slot
  induction slot using Fin.addCases with
  | left i =>
      simpa only [localCycleReplacementChoice_front,
        Equiv.Perm.mul_apply, frontCycleRotation_front_first,
        frontCycleRotation_front_second] using hfront i
  | right i =>
      simpa only [localCycleReplacementChoice_tail,
        Equiv.Perm.mul_apply, frontCycleRotation_tail_first,
        frontCycleRotation_tail_second] using
        hfirst (Fin.natAdd k i)

/-- A single false-started alternating factor can be flipped inside a
perfect matching. The second choice uses the other factor edges on the
front slots and preserves all old choices on the tail slots. -/
theorem alternatingFactor_has_localReplacement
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
      (∀ i : Fin k,
        let slot := Fin.castAdd r i
        representation.val.2 slot =
            alternatingFactorFirstChoice edges first second
              hfirst hsecond cycle hcycle state hstate hcard i ∧
          representation.val.1 (blockFirst slot) =
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockFirst i)).val.1 ∧
          representation.val.1 (blockSecond slot) =
            (alternatingFactorPosition edges first second hfirst hsecond
              cycle hcycle state hstate hcard (blockSecond i)).val.1) ∧
        IsMatchingChoice edges
          (representation.val.1 * frontCycleRotation k r)
          (localCycleReplacementChoice representation.val.2
            (alternatingFactorSecondChoice edges first second
              hfirst hsecond cycle hcycle state hstate hcard)) := by
  obtain ⟨representation, hprefix⟩ :=
    alternatingFactor_has_oriented_firstRepresentation_prefix
      edges first second hfirst hsecond cycle hcycle state hstate hcard hstart
  refine ⟨representation, ?_,
    localCycleReplacementChoice_fits edges representation.val.1
      representation.val.2
      (alternatingFactorSecondChoice edges first second
        hfirst hsecond cycle hcycle state hstate hcard)
      representation.property.1 ?_⟩
  · intro i
    have hcast : Fin.castLE (alternatingFactor_pairCount_le
        edges first second hfirst hsecond cycle hcycle state hstate hcard) i =
        Fin.castAdd r i := Fin.ext rfl
    simpa only [hcast] using hprefix i
  intro i
  have hcast (j : Fin k) :
      Fin.castLE (alternatingFactor_pairCount_le edges first second
        hfirst hsecond cycle hcycle state hstate hcard) j =
        Fin.castAdd r j := Fin.ext rfl
  have hcurrent :
      representation.val.1 (blockSecond (Fin.castAdd r i)) =
        (alternatingFactorPosition edges first second hfirst hsecond
          cycle hcycle state hstate hcard (blockSecond i)).val.1 := by
    simpa only [hcast] using (hprefix i).2.2
  have hnext :
      representation.val.1
          (blockFirst (Fin.castAdd r (finRotate k i))) =
        (alternatingFactorPosition edges first second hfirst hsecond
          cycle hcycle state hstate hcard
          (blockFirst (finRotate k i))).val.1 := by
    simpa only [hcast] using (hprefix (finRotate k i)).2.1
  rw [hcurrent, hnext]
  exact alternatingFactorSecondChoice_fits edges first second
    hfirst hsecond cycle hcycle state hstate hcard i

/-- The labelled edge set after one local flip is obtained by removing
this factor's first-matching edges and inserting its second-matching
edges. Other alternating factors remain exactly as they were. -/
theorem alternatingFactor_localReplacement_selectedEdges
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
          (first \
            (alternatingFactorEdges edges first second hfirst hsecond
              cycle).filter (fun row => row ∈ first)) ∪
            (alternatingFactorEdges edges first second hfirst hsecond
              cycle).filter (fun row => row ∈ second) := by
  obtain ⟨representation, hfront, hnew⟩ :=
    alternatingFactor_has_localReplacement edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart
  refine ⟨representation, hnew, ?_⟩
  have hfrontImage :
      Finset.univ.image (fun i : Fin k =>
        representation.val.2 (Fin.castAdd r i)) =
      Finset.univ.image
        (alternatingFactorFirstChoice edges first second hfirst hsecond
          cycle hcycle state hstate hcard) := by
    apply Finset.image_congr
    intro i _
    exact (hfront i).1
  calc
    selectedEdges (localCycleReplacementChoice representation.val.2
        (alternatingFactorSecondChoice edges first second
          hfirst hsecond cycle hcycle state hstate hcard)) =
      (selectedEdges representation.val.2 \
        Finset.univ.image (fun i : Fin k =>
          representation.val.2 (Fin.castAdd r i))) ∪
        Finset.univ.image
          (alternatingFactorSecondChoice edges first second
            hfirst hsecond cycle hcycle state hstate hcard) :=
      selectedEdges_localCycleReplacement representation.val.2 _
        (matchingChoice_injective edges representation.val.1
          representation.val.2 representation.property.1)
    _ = _ := by
      rw [representation.property.2, hfrontImage,
        alternatingFactorFirstChoice_image edges first second
          hfirst hsecond cycle hcycle state hstate hcard hstart,
        alternatingFactorSecondChoice_image edges first second
          hfirst hsecond cycle hcycle state hstate hcard hstart]

end
end SymPlGH.Algorithm.Pfaffian
