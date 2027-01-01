module

public import SymPlGH.Problem.Matching.MatchingSupportedFactorDeparture
public import SymPlGH.Algorithm.Pfaffian.FaceRegionBoundaryOrbit

/-!
# Partial-rotation orbits along a supported alternating factor

The finite-map boundary sector is traversed by the actual ordered
alternating factor. This module transports the generic local rotation
step to the matching input's row/flag map.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical symmDiff

noncomputable section

variable {K : Type} [Field K] {m : ℕ}
variable (degrees : List ℕ) (weights : List K) (code : RawCode)
variable (hcode : code.WellFormed (palette degrees weights))
variable (hvertices : code.left.length = 2 * m)
variable (first second : Finset (Fin code.right.length))
variable (hfirst : IsPerfectSelection
  (allMatchingGraphEdges degrees weights code hcode hvertices) first)
variable (hsecond : IsPerfectSelection
  (allMatchingGraphEdges degrees weights code hcode hvertices) second)
variable (hweightFirst : (∏ row ∈ first,
  (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
variable (hweightSecond : (∏ row ∈ second,
  (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
variable (cycle : Equiv.Perm
  {state : Fin (2 * m) × Bool //
    DiffersAt
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond state.1})
variable (hcycle : cycle ∈
  (alternatingDifferenceStep
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond).cycleFactorsFinset)
variable (state : {state : Fin (2 * m) × Bool //
  DiffersAt
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond state.1})
variable (hstate : state ∈ cycle.supportFinset)

/-- Consecutive departures on a supported factor lie in the same
partial-rotation orbit when both use the chosen face-region side. -/
theorem supportedFactorDepartureDart_nextSameCycle
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (hside : ∀ witness : {witness : _ // witness ∈ cycle.supportFinset},
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness) ∈ region)
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    (faceRegionRotation (rowGraphSystem degrees weights code hcode)
      (rowPairing_involutive
        (rowGraphSystem degrees weights code hcode)
        (rowGraphSystem_pairing_flag degrees weights code hcode))
      region).SameCycle
      (⟨supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate witness, hside witness⟩ :
        FaceRegionDart
          (rowGraphSystem degrees weights code hcode) region)
      (⟨supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate
        (supportedFactorStep degrees weights code hcode hvertices
          first second hfirst hsecond cycle witness),
        hside (supportedFactorStep degrees weights code hcode hvertices
          first second hfirst hsecond cycle witness)⟩ :
        FaceRegionDart
          (rowGraphSystem degrees weights code hcode) region) := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let cycleRows := alternatingFactorEdges edges first second
    hfirst hsecond cycle
  have hsubset : cycleRows ⊆ first ∆ second :=
    alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle
  have hflipped : IsPerfectSelection edges (first ∆ cycleRows) :=
    alternatingFactor_flip_perfect
      edges first second hfirst hsecond cycle hcycle
  apply matchingFlip_boundaryStep_sameCycle
    (rowGraphSystem degrees weights code hcode)
    (rowGraphSystem_pairing_flag degrees weights code hcode)
    edges
    (rowVertexToMatchingVertex degrees weights code hcode hvertices)
    first cycleRows hfirst hflipped
  · intro row hrow
    have hpair := supportedDifference_row_endpoints
      degrees weights code hcode hvertices first second
      hweightFirst hweightSecond row (hsubset hrow)
    exact ⟨(rowVertexToMatchingVertex_source
      degrees weights code hcode hvertices row).trans hpair.1.symm,
      (rowVertexToMatchingVertex_target
        degrees weights code hcode hvertices row).trans hpair.2.symm⟩
  · exact hboundary
  · exact supportedFactorDepartureDart_nextVertexOrbit
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness
  · exact supportedFactorDepartureDart_mem_factor
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness
  · exact supportedFactorDepartureDart_mem_factor
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate
      (supportedFactorStep degrees weights code hcode hvertices
        first second hfirst hsecond cycle witness)
  · exact supportedFactorDepartureDart_nextRow_ne
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness

/-- All region-side departures of one supported factor lie in the
same orbit of the partial face-region rotation. -/
theorem supportedFactorDepartureDarts_sameCycle
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (hside : ∀ witness : {witness : _ // witness ∈ cycle.supportFinset},
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness) ∈ region)
    (firstWitness secondWitness :
      {witness : _ // witness ∈ cycle.supportFinset}) :
    (faceRegionRotation (rowGraphSystem degrees weights code hcode)
      (rowPairing_involutive
        (rowGraphSystem degrees weights code hcode)
        (rowGraphSystem_pairing_flag degrees weights code hcode))
      region).SameCycle
      (⟨supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate firstWitness, hside firstWitness⟩ :
        FaceRegionDart
          (rowGraphSystem degrees weights code hcode) region)
      (⟨supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate secondWitness, hside secondWitness⟩ :
        FaceRegionDart
          (rowGraphSystem degrees weights code hcode) region) := by
  classical
  let system := rowGraphSystem degrees weights code hcode
  let rotation := faceRegionRotation system
    (rowPairing_involutive system
      (rowGraphSystem_pairing_flag degrees weights code hcode)) region
  let base : FaceRegionDart system region :=
    ⟨supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate ⟨state, hstate⟩, hside ⟨state, hstate⟩⟩
  let value (witness : {state : Fin (2 * m) × Bool //
      DiffersAt
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond state.1}) :
      OrbitQuotient rotation :=
    if hwitness : witness ∈ cycle.supportFinset then
      ⟦(⟨supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate ⟨witness, hwitness⟩,
        hside ⟨witness, hwitness⟩⟩ : FaceRegionDart system region)⟧
    else ⟦base⟧
  have hstep : ∀ witness ∈ cycle.supportFinset,
      value (cycle witness) = value witness := by
    intro witness hwitness
    have hnext : cycle witness ∈ cycle.supportFinset :=
      cycle.apply_mem_supportFinset.mpr hwitness
    have hlocal := supportedFactorDepartureDart_nextSameCycle
      degrees weights code hcode hvertices first second hfirst hsecond
      hweightFirst hweightSecond cycle hcycle state hstate
      region hboundary hside ⟨witness, hwitness⟩
    dsimp only [value]
    simp only [dite_eq_left hwitness, dite_eq_left hnext]
    exact Quotient.sound hlocal.symm
  have hcycleIs : cycle.IsCycle :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).1
  have hconst := value_constant_on_cycle_support cycle hcycleIs
    value hstep firstWitness.property secondWitness.property
  have hquotient :
      (⟦(⟨supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate firstWitness, hside firstWitness⟩ :
          FaceRegionDart system region)⟧ : OrbitQuotient rotation) =
      ⟦(⟨supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate secondWitness, hside secondWitness⟩ :
          FaceRegionDart system region)⟧ := by
    simpa only [value, dite_eq_left firstWitness.property,
      dite_eq_left secondWitness.property] using hconst
  exact Quotient.exact hquotient

/-- Every region-side dart of a factor boundary is the chosen
departure dart of a unique labelled factor row. -/
theorem supportedFactorBoundaryDart_eq_departure
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (hside : ∀ witness : {witness : _ // witness ∈ cycle.supportFinset},
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness) ∈ region)
    (dart : FaceRegionDart
      (rowGraphSystem degrees weights code hcode) region)
    (hrow : dart.val.1 ∈ faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region) :
    ∃ witness : {witness : _ // witness ∈ cycle.supportFinset},
      dart =
        (⟨supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness, hside witness⟩ :
          FaceRegionDart
            (rowGraphSystem degrees weights code hcode) region) := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  have hfactor : dart.val.1 ∈
      alternatingFactorEdges edges first second hfirst hsecond cycle :=
    hboundary ▸ hrow
  obtain ⟨witness, hwitness, hlabel⟩ :=
    Finset.mem_image.mp hfactor
  let chosen : {witness : _ // witness ∈ cycle.supportFinset} :=
    ⟨witness, hwitness⟩
  have hchosenRow :
      (supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate chosen).1 = dart.val.1 := by
    simpa only [supportedFactorDepartureDart, chosen] using hlabel
  refine ⟨chosen, ?_⟩
  apply faceRegionBoundaryDart_uniqueForRow
    (rowGraphSystem degrees weights code hcode)
    (rowGraphSystem_pairing_flag degrees weights code hcode)
    region dart _ hchosenRow.symm hrow

/-- All region-side boundary darts of a supported factor belong to
one partial-rotation orbit. -/
theorem supportedFactor_boundaryDarts_connected
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (hside : ∀ witness : {witness : _ // witness ∈ cycle.supportFinset},
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness) ∈ region)
    (firstDart secondDart : FaceRegionDart
      (rowGraphSystem degrees weights code hcode) region)
    (hfirstRow : firstDart.val.1 ∈ faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region)
    (hsecondRow : secondDart.val.1 ∈ faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region) :
    (faceRegionRotation (rowGraphSystem degrees weights code hcode)
      (rowPairing_involutive
        (rowGraphSystem degrees weights code hcode)
        (rowGraphSystem_pairing_flag degrees weights code hcode))
      region).SameCycle firstDart secondDart := by
  obtain ⟨firstWitness, hfirstEq⟩ :=
    supportedFactorBoundaryDart_eq_departure
      degrees weights code hcode hvertices first second hfirst hsecond
      hweightFirst hweightSecond cycle hcycle state hstate
      region hboundary hside firstDart hfirstRow
  obtain ⟨secondWitness, hsecondEq⟩ :=
    supportedFactorBoundaryDart_eq_departure
      degrees weights code hcode hvertices first second hfirst hsecond
      hweightFirst hweightSecond cycle hcycle state hstate
      region hboundary hside secondDart hsecondRow
  subst firstDart
  subst secondDart
  exact supportedFactorDepartureDarts_sameCycle
    degrees weights code hcode hvertices first second hfirst hsecond
    hweightFirst hweightSecond cycle hcycle state hstate
    region hboundary hside firstWitness secondWitness

/-- A face region on the selected side of a supported alternating
factor has odd Euler cell count. -/
theorem supportedFactor_regionOddEuler
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (hside : ∀ witness : {witness : _ // witness ∈ cycle.supportFinset},
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness) ∈ region) :
    FaceRegionOddEuler
      (rowGraphSystem degrees weights code hcode) region := by
  let baseWitness : {witness : _ // witness ∈ cycle.supportFinset} :=
    ⟨state, hstate⟩
  let base : FaceRegionDart
      (rowGraphSystem degrees weights code hcode) region :=
    ⟨supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate baseWitness, hside baseWitness⟩
  have hbase : base.val.1 ∈ faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region := by
    rw [hboundary]
    exact supportedFactorDepartureDart_mem_factor
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate baseWitness
  apply faceRegionOddEuler_of_boundaryDarts_connected
    (rowGraphSystem degrees weights code hcode)
    (rowGraphSystem_pairing_flag degrees weights code hcode)
    region base hbase
  intro firstDart secondDart hfirstRow hsecondRow
  exact supportedFactor_boundaryDarts_connected
    degrees weights code hcode hvertices first second hfirst hsecond
    hweightFirst hweightSecond cycle hcycle state hstate
    region hboundary hside firstDart secondDart hfirstRow hsecondRow

include hweightFirst hweightSecond in
/-- Planarity supplies a factor boundary region satisfying both the
ordered traversal certificate and the odd Euler condition. -/
theorem supportedFactor_exists_boundsFaceRegion_oddEuler
    {k : ℕ}
    (hcard : cycle.supportFinset.card = 2 * k)
    (hplanar : code.IsPlane) :
    ∃ region : Finset
        (FaceOrbit (rowGraphSystem degrees weights code hcode)),
      AlternatingFactorBoundsFaceRegion
        (rowGraphSystem degrees weights code hcode)
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond cycle hcycle state hstate hcard region ∧
      FaceRegionOddEuler
        (rowGraphSystem degrees weights code hcode) region := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let system := rowGraphSystem degrees weights code hcode
  let position := alternatingFactorPosition edges first second
    hfirst hsecond cycle hcycle state hstate hcard
  obtain ⟨region, hboundary, hside⟩ :=
    supportedFactor_exists_faceRegion_departureSide
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate hplanar
  have hsteps (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
      let row := alternatingEdge edges first second
        hfirst hsecond witness.val.val
      faceRegionBoundaryStart system edges region row =
          witness.val.val.1 ∧
        faceRegionBoundaryEnd system edges region row =
          (cycle witness.val).val.1 :=
    supportedFactorDepartureDart_boundaryStartEnd
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate region hboundary witness (hside witness)
  have hodd := supportedFactor_regionOddEuler
    degrees weights code hcode hvertices first second hfirst hsecond
    hweightFirst hweightSecond cycle hcycle state hstate
    region hboundary hside
  refine ⟨region, ?_, hodd⟩
  change faceRegionBoundaryRows system region =
      alternatingFactorEdges edges first second hfirst hsecond cycle ∧
    (∀ i : Fin k,
      (position (blockFirst i)).val.1 =
          faceRegionBoundaryStart system edges region
            (alternatingFactorFirstChoice edges first second
              hfirst hsecond cycle hcycle state hstate hcard i) ∧
        (position (blockSecond i)).val.1 =
          faceRegionBoundaryEnd system edges region
            (alternatingFactorFirstChoice edges first second
              hfirst hsecond cycle hcycle state hstate hcard i)) ∧
    (∀ i : Fin k,
      (position (blockSecond i)).val.1 =
          faceRegionBoundaryStart system edges region
            (alternatingFactorSecondChoice edges first second
              hfirst hsecond cycle hcycle state hstate hcard i) ∧
        (position (blockFirst (finRotate k i))).val.1 =
          faceRegionBoundaryEnd system edges region
            (alternatingFactorSecondChoice edges first second
              hfirst hsecond cycle hcycle state hstate hcard i))
  refine ⟨hboundary, ?_, ?_⟩
  · intro i
    let witness : {witness : _ // witness ∈ cycle.supportFinset} :=
      ⟨position (blockFirst i),
        alternatingFactorPosition_mem_support
          edges first second hfirst hsecond cycle hcycle
          state hstate hcard (blockFirst i)⟩
    have hstep := hsteps witness
    have hnext := alternatingFactorPosition_next_eq_cycle
      edges first second hfirst hsecond cycle hcycle
      state hstate hcard (blockFirst i)
    rw [finRotate_blockFirst] at hnext
    change position (blockSecond i) =
      cycle (position (blockFirst i)) at hnext
    exact ⟨hstep.1.symm, by rw [hnext]; exact hstep.2.symm⟩
  · intro i
    let witness : {witness : _ // witness ∈ cycle.supportFinset} :=
      ⟨position (blockSecond i),
        alternatingFactorPosition_mem_support
          edges first second hfirst hsecond cycle hcycle
          state hstate hcard (blockSecond i)⟩
    have hstep := hsteps witness
    have hnext := alternatingFactorPosition_next_eq_cycle
      edges first second hfirst hsecond cycle hcycle
      state hstate hcard (blockSecond i)
    rw [finRotate_blockSecond] at hnext
    change position (blockFirst (finRotate k i)) =
      cycle (position (blockSecond i)) at hnext
    exact ⟨hstep.1.symm, by rw [hnext]; exact hstep.2.symm⟩

end
end SymPlGH.Problem.Matching
