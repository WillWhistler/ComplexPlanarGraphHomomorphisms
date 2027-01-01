module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionDirection
public import SymPlGH.Algorithm.Pfaffian.MatchingSupportedReorientedCycleParity

/-!
# Face-region certificate for an alternating cycle

A certificate identifies one ordered alternating factor with the
boundary of a set of face orbits. It records labelled boundary rows
and the two endpoints of every ordered step. Odd face counts and the
disk Euler parity then imply the exact reoriented cycle condition.
The construction of such a region from planarity is a separate task.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open scoped Classical symmDiff

noncomputable section

/-- A product over an edge subset of a matching symmetric difference
splits between the two matching colours. -/
theorem finset_prod_partition_symmDiff
    {E M : Type*} [DecidableEq E] [CommMonoid M]
    (first second cycleEdges : Finset E)
    (hcycle : cycleEdges ⊆ first ∆ second) (f : E → M) :
    (∏ row ∈ cycleEdges, f row) =
      (∏ row ∈ cycleEdges.filter (fun row => row ∈ first), f row) *
        (∏ row ∈ cycleEdges.filter (fun row => row ∈ second), f row) := by
  let firstPart := cycleEdges.filter (fun row => row ∈ first)
  let secondPart := cycleEdges.filter (fun row => row ∈ second)
  have hdisjoint : Disjoint firstPart secondPart := by
    apply Finset.disjoint_left.mpr
    intro row hfirstRow hsecondRow
    have hmem := (Finset.mem_filter.mp hfirstRow).1
    have hfirst := (Finset.mem_filter.mp hfirstRow).2
    have hsecond := (Finset.mem_filter.mp hsecondRow).2
    rcases Finset.mem_symmDiff.mp (hcycle hmem) with
      ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hsecond
    · exact hnot hfirst
  have hunion : firstPart ∪ secondPart = cycleEdges := by
    ext row
    constructor
    · intro hrow
      rcases Finset.mem_union.mp hrow with hrow | hrow
      · exact (Finset.mem_filter.mp hrow).1
      · exact (Finset.mem_filter.mp hrow).1
    · intro hrow
      rcases Finset.mem_symmDiff.mp (hcycle hrow) with hfirst | hsecond
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hrow, hfirst.1⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hrow, hsecond.1⟩))
  conv_lhs => rw [← hunion]
  rw [Finset.prod_union hdisjoint]

/-- Geometric data saying that a face region has precisely the
labelled rows of one alternating factor as boundary, traversed in the
factor's specified cyclic order with the region on one fixed side. -/
def AlternatingFactorBoundsFaceRegion
    {K : Type} {m e k : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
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
    (region : Finset (FaceOrbit system)) : Prop :=
  let firstChoice := alternatingFactorFirstChoice edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  let secondChoice := alternatingFactorSecondChoice edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  let position := alternatingFactorPosition edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  faceRegionBoundaryRows system region =
      alternatingFactorEdges edges first second hfirst hsecond cycle ∧
    (∀ i : Fin k,
      (position (blockFirst i)).val.1 =
          faceRegionBoundaryStart system edges region (firstChoice i) ∧
        (position (blockSecond i)).val.1 =
          faceRegionBoundaryEnd system edges region (firstChoice i)) ∧
    (∀ i : Fin k,
      (position (blockSecond i)).val.1 =
          faceRegionBoundaryStart system edges region (secondChoice i) ∧
        (position (blockFirst (finRotate k i))).val.1 =
          faceRegionBoundaryEnd system edges region (secondChoice i))

/-- The ordered product along a certified alternating cycle equals
the direction product along the corresponding face-region boundary. -/
theorem alternatingFactor_reorientedDirectionProduct_eq_faceRegionBoundary
    {K : Type} {m e k : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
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
    (region : Finset (FaceOrbit system))
    (hbounds : AlternatingFactorBoundsFaceRegion system edges first second
      hfirst hsecond cycle hcycle state hstate hcard region)
    (flip : Fin e → ZMod 2) :
    orientationCharacter (fun row => zmod2FlipBool (flip row))
        (alternatingFactorEdges edges first second hfirst hsecond cycle) *
      alternatingFactorDirectionProduct edges first second
        hfirst hsecond cycle hcycle state hstate hcard =
      ∏ row ∈ faceRegionBoundaryRows system region,
        directionSign
          (reorientEdges edges (fun row => zmod2FlipBool (flip row)) row)
          (faceRegionBoundaryStart system edges region row)
          (faceRegionBoundaryEnd system edges region row) := by
  classical
  let firstChoice := alternatingFactorFirstChoice edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  let secondChoice := alternatingFactorSecondChoice edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  let position := alternatingFactorPosition edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  let cycleEdges := alternatingFactorEdges edges first second
    hfirst hsecond cycle
  let f : Fin e → ℤ := fun row =>
    directionSign
      (reorientEdges edges (fun row => zmod2FlipBool (flip row)) row)
      (faceRegionBoundaryStart system edges region row)
      (faceRegionBoundaryEnd system edges region row)
  obtain ⟨hboundary, hfirstWalk, hsecondWalk⟩ := hbounds
  have hfirstProd :
      (∏ i : Fin k,
        directionSign
          (reorientEdges edges (fun row => zmod2FlipBool (flip row))
            (firstChoice i))
          (position (blockFirst i)).val.1
          (position (blockSecond i)).val.1) =
        ∏ row ∈ cycleEdges.filter (fun row => row ∈ first), f row := by
    rw [← alternatingFactorFirstChoice_image edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart]
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro i _
      rw [(hfirstWalk i).1, (hfirstWalk i).2]
    · exact fun i _ j _ hij => alternatingFactorFirstChoice_injective
        edges first second hfirst hsecond cycle hcycle state hstate hcard hij
  have hsecondProd :
      (∏ i : Fin k,
        directionSign
          (reorientEdges edges (fun row => zmod2FlipBool (flip row))
            (secondChoice i))
          (position (blockSecond i)).val.1
          (position (blockFirst (finRotate k i))).val.1) =
        ∏ row ∈ cycleEdges.filter (fun row => row ∈ second), f row := by
    rw [← alternatingFactorSecondChoice_image edges first second
      hfirst hsecond cycle hcycle state hstate hcard hstart]
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro i _
      rw [(hsecondWalk i).1, (hsecondWalk i).2]
    · exact fun i _ j _ hij => alternatingFactorSecondChoice_injective
        edges first second hfirst hsecond cycle hcycle state hstate hcard hij
  have hsubset : cycleEdges ⊆ first ∆ second :=
    alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle
  have hpartition := finset_prod_partition_symmDiff
    first second cycleEdges hsubset f
  have hreorient := alternatingFactorDirectionProduct_reorient
    edges first second hfirst hsecond cycle hcycle state hstate hcard
      hstart (fun row => zmod2FlipBool (flip row))
  dsimp only at hreorient
  rw [← hreorient, hboundary]
  rw [hfirstProd, hsecondProd]
  exact hpartition.symm

/-- Odd oriented face counts and the disk parity turn a certified
alternating cycle into the reoriented direction condition `-1`. -/
theorem alternatingFactor_negativeDirection_of_faceRegion
    {K : Type} {m e k : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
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
    (region : Finset (FaceOrbit system))
    (hbounds : AlternatingFactorBoundsFaceRegion system edges first second
      hfirst hsecond cycle hcycle state hstate hcard region)
    (flip : Fin e → ZMod 2)
    (hfaces : ∀ face ∈ region, orientedFaceParity system flip face = 1)
    (hregion : Odd (region.card +
      (faceRegionInternalRows system region).card)) :
    orientationCharacter (fun row => zmod2FlipBool (flip row))
        (alternatingFactorEdges edges first second hfirst hsecond cycle) *
      alternatingFactorDirectionProduct edges first second
        hfirst hsecond cycle hcycle state hstate hcard = -1 := by
  have hboundary := (show
    faceRegionBoundaryRows system region =
      alternatingFactorEdges edges first second hfirst hsecond cycle
    from hbounds.1)
  have heven : Even (faceRegionBoundaryRows system region).card := by
    rw [hboundary, alternatingFactorEdges_card_eq_support
      edges first second hfirst hsecond cycle hcycle, hcard]
    exact even_two_mul k
  rw [alternatingFactor_reorientedDirectionProduct_eq_faceRegionBoundary
    system edges first second hfirst hsecond cycle hcycle state hstate
      hcard hstart region hbounds flip]
  exact faceRegionBoundaryDirectionProduct_eq_neg_one
    system edges region flip heven hfaces hregion

/-- The geometric obligation for the supported Kasteleyn theorem:
every contributing alternating factor bounds a face region whose
boundary follows its ordered walk and whose face/internal-row count
is odd. No orientation choice is included in this property. -/
def HasSupportedAlternatingFaceRegions
    {K : Type} [Field K] {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (edges : Fin e → Edge K (2 * m)) : Prop :=
  ∀ (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (_hfirstWeight : (∏ row ∈ first, (edges row).weight) ≠ 0)
    (_hsecondWeight : (∏ row ∈ second, (edges row).weight) ≠ 0)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (k : ℕ) (hcard : cycle.supportFinset.card = 2 * k),
    state.val.2 = false →
      ∃ region : Finset (FaceOrbit system),
        AlternatingFactorBoundsFaceRegion system edges first second
          hfirst hsecond cycle hcycle state hstate hcard region ∧
        Odd (region.card + (faceRegionInternalRows system region).card)

/-- Once the geometric face-region obligation holds, any odd-face
orientation solves the supported reoriented cycle equations. -/
theorem hasNegativeSupportedReorientedDirections_of_faceRegions
    {K : Type} [Field K] {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (edges : Fin e → Edge K (2 * m))
    (hregions : HasSupportedAlternatingFaceRegions system edges)
    (flip : Fin e → ZMod 2)
    (hfaces : ∀ face : FaceOrbit system,
      orientedFaceParity system flip face = 1) :
    HasNegativeSupportedReorientedDirections edges
      (fun row => zmod2FlipBool (flip row)) := by
  intro first second hfirst hsecond hfirstWeight hsecondWeight
    cycle hcycle state hstate k hcard hstart
  obtain ⟨region, hbounds, hodd⟩ :=
    hregions first second hfirst hsecond hfirstWeight hsecondWeight
      cycle hcycle state hstate k hcard hstart
  exact alternatingFactor_negativeDirection_of_faceRegion
    system edges first second hfirst hsecond cycle hcycle state hstate
      hcard hstart region hbounds flip
      (fun face _ => hfaces face) hodd

end
end SymPlGH.Algorithm.Pfaffian
