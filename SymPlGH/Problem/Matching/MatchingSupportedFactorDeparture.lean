module

public import SymPlGH.Problem.Matching.MatchingSupportedCycleFaceCuts
public import SymPlGH.Problem.Matching.MatchingSupportedAllComponentFaceCuts
public import SymPlGH.Algorithm.Pfaffian.MatchingCycleIndexedWalk
public import SymPlGH.Algorithm.Pfaffian.FaceRegionComplement
public import SymPlGH.Algorithm.Pfaffian.FaceRegionBoundaryDart
public import SymPlGH.Algorithm.Pfaffian.MatchingCycleFaceRegionCriterion

/-!
# Departure darts of a supported alternating factor

For each tagged state in a contributing alternating factor, choose the
actual right-row flag from which its ordered edge step departs. The
chosen flag carries the current left vertex; its paired flag carries
the successor left vertex. These are the darts used to propagate a
face-region side around the factor.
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

include hcycle hstate

/-- A state on the factor's support occurs in its ordered list from
the chosen start. -/
theorem factorWitness_mem_list
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    witness.val ∈ alternatingFactorList
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond cycle state := by
  exact (alternatingFactorList_mem_iff_support
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond cycle hcycle state hstate
    witness.val).mpr witness.property

include hweightFirst hweightSecond

/-- The actual flag from which a factor state traverses its labelled
right-row edge. -/
def supportedFactorDepartureFlag
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) : Fin 2 := by
  have hmem := factorWitness_mem_list degrees weights code hcode hvertices
    first second hfirst hsecond cycle hcycle state hstate witness
  exact Classical.choose
    (supportedAlternatingFactor_next_flagPair
      degrees weights code hcode hvertices first second hfirst hsecond
      hweightFirst hweightSecond cycle hcycle state witness.val hmem)

/-- The chosen departure flag has the current vertex; its opposite
flag has the successor vertex in the ordered list. -/
theorem supportedFactorDepartureFlag_spec
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    let row := alternatingEdge
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond witness.val.val
    let flag := supportedFactorDepartureFlag
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness
    witness.val.val.1 =
        finCongr hvertices
          (endpointVertex degrees weights code hcode row flag) ∧
      (List.next (alternatingFactorList
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond cycle state)
        witness.val
        (factorWitness_mem_list degrees weights code hcode hvertices
          first second hfirst hsecond cycle hcycle state hstate witness)).val.1 =
        finCongr hvertices
          (endpointVertex degrees weights code hcode row
            (Equiv.swap 0 1 flag)) := by
  unfold supportedFactorDepartureFlag
  exact Classical.choose_spec
    (supportedAlternatingFactor_next_flagPair
      degrees weights code hcode hvertices first second hfirst hsecond
      hweightFirst hweightSecond cycle hcycle state witness.val
      (factorWitness_mem_list degrees weights code hcode hvertices
        first second hfirst hsecond cycle hcycle state hstate witness))

/-- The labelled dart traversed at a factor state, with its tail at
that state's current vertex. -/
def supportedFactorDepartureDart
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    Fin code.right.length × Fin 2 :=
  (alternatingEdge
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond witness.val.val,
    supportedFactorDepartureFlag degrees weights code hcode hvertices
      first second hfirst hsecond hweightFirst hweightSecond
      cycle hcycle state hstate witness)

/-- One step along the factor cycle, still viewed as a supported
state. -/
def supportedFactorStep
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    {witness : _ // witness ∈ cycle.supportFinset} :=
  ⟨cycle witness.val, cycle.apply_mem_supportFinset.mpr witness.property⟩

/-- The departure dart's vertex orbit is the current vertex of the
tagged alternating walk. -/
theorem supportedFactorDepartureDart_startVertex
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    rowVertexToMatchingVertex degrees weights code hcode hvertices
      (vertexOrbitOfDart
        (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness)) = witness.val.val.1 := by
  let row := alternatingEdge
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond witness.val.val
  let flag := supportedFactorDepartureFlag
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness
  have hspec := (supportedFactorDepartureFlag_spec
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness).1
  exact (rowVertexToMatchingVertex_flag
    degrees weights code hcode hvertices row flag).trans hspec.symm

/-- The paired dart's vertex orbit is the next vertex of the tagged
alternating walk. -/
theorem supportedFactorDepartureDart_endVertex
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    rowVertexToMatchingVertex degrees weights code hcode hvertices
      (vertexOrbitOfDart
        (rowGraphSystem degrees weights code hcode)
        ((rowGraphSystem degrees weights code hcode).right
          (supportedFactorDepartureDart
            degrees weights code hcode hvertices first second
            hfirst hsecond hweightFirst hweightSecond cycle hcycle
            state hstate witness))) =
      (cycle witness.val).val.1 := by
  let row := alternatingEdge
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond witness.val.val
  let flag := supportedFactorDepartureFlag
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness
  have hspec := (supportedFactorDepartureFlag_spec
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness).2
  have hnext := alternatingFactorList_next_eq_step
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond cycle hcycle state witness.val
    (factorWitness_mem_list degrees weights code hcode hvertices
      first second hfirst hsecond cycle hcycle state hstate witness)
  have hcycleStep :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).2
      witness.val witness.property
  rw [hnext, ← hcycleStep] at hspec
  rw [rowGraphSystem_pairing_flag]
  exact (rowVertexToMatchingVertex_flag
    degrees weights code hcode hvertices row
    (Equiv.swap 0 1 flag)).trans hspec.symm

/-- The paired endpoint of one departure dart is the current vertex
orbit of the next departure dart. -/
theorem supportedFactorDepartureDart_nextVertexOrbit
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    vertexOrbitOfDart
        (rowGraphSystem degrees weights code hcode)
        ((rowGraphSystem degrees weights code hcode).right
          (supportedFactorDepartureDart
            degrees weights code hcode hvertices first second
            hfirst hsecond hweightFirst hweightSecond cycle hcycle
            state hstate witness)) =
      vertexOrbitOfDart
        (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate
          (supportedFactorStep degrees weights code hcode hvertices
            first second hfirst hsecond cycle witness)) := by
  apply (rowVertexToMatchingVertex
    degrees weights code hcode hvertices).injective
  rw [supportedFactorDepartureDart_endVertex
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness]
  rw [supportedFactorDepartureDart_startVertex
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate
    (supportedFactorStep degrees weights code hcode hvertices
      first second hfirst hsecond cycle witness)]
  rfl

/-- Every chosen departure dart is a labelled row of the factor. -/
theorem supportedFactorDepartureDart_mem_factor
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    (supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness).1 ∈
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle := by
  change alternatingEdge
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond witness.val.val ∈
      alternatingFactorEdges
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond cycle
  exact Finset.mem_image.mpr ⟨witness.val, witness.property, rfl⟩

/-- Consecutive departure darts of a factor have distinct labelled
rows, even in the two-edge parallel cycle. -/
theorem supportedFactorDepartureDart_nextRow_ne
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    (supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness).1 ≠
    (supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate
      (supportedFactorStep degrees weights code hcode hvertices
        first second hfirst hsecond cycle witness)).1 := by
  intro hrow
  have hstepSupport : cycle witness.val ∈ cycle.supportFinset :=
    cycle.apply_mem_supportFinset.mpr witness.property
  have hsame := alternatingEdge_injective_on_factor
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond cycle hcycle
    witness.property hstepSupport
    (by simpa only [supportedFactorDepartureDart,
        supportedFactorStep] using hrow)
  exact (Equiv.Perm.mem_supportFinset_iff.mp witness.property) hsame.symm

/-- The chosen face-region side is unchanged from one departure
dart to its cyclic successor. -/
theorem supportedFactorDepartureDart_side_next
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (witness : {witness : _ // witness ∈ cycle.supportFinset}) :
    faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate witness) ∈ region ↔
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate
          (supportedFactorStep degrees weights code hcode hvertices
            first second hfirst hsecond cycle witness)) ∈ region := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let cycleRows := alternatingFactorEdges edges first second
    hfirst hsecond cycle
  have hsubset : cycleRows ⊆ first ∆ second :=
    alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle
  have hflipped : IsPerfectSelection edges (first ∆ cycleRows) :=
    alternatingFactor_flip_perfect
      edges first second hfirst hsecond cycle hcycle
  exact supportedFlipRows_boundaryStep_sameSide
    degrees weights code hcode hvertices
    first second cycleRows hfirst hsecond
    hweightFirst hweightSecond hsubset hflipped
    region hboundary
    (supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness)
    (supportedFactorDepartureDart
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate
      (supportedFactorStep degrees weights code hcode hvertices
        first second hfirst hsecond cycle witness))
    (supportedFactorDepartureDart_nextVertexOrbit
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness)
    (supportedFactorDepartureDart_mem_factor
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness)
    (supportedFactorDepartureDart_mem_factor
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate
      (supportedFactorStep degrees weights code hcode hvertices
        first second hfirst hsecond cycle witness))
    (supportedFactorDepartureDart_nextRow_ne
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness)

/-- Every departure dart in the supported factor sees the same side
of a region whose boundary is exactly the factor. -/
theorem supportedFactorDepartureDart_side_constant
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (firstWitness secondWitness :
      {witness : _ // witness ∈ cycle.supportFinset}) :
    faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate firstWitness) ∈ region ↔
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate secondWitness) ∈ region := by
  let side :
      {state : Fin (2 * m) × Bool //
        DiffersAt
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond state.1} → Prop :=
    fun witness =>
      if hwitness : witness ∈ cycle.supportFinset then
        faceSource (rowGraphSystem degrees weights code hcode)
          (supportedFactorDepartureDart
            degrees weights code hcode hvertices first second
            hfirst hsecond hweightFirst hweightSecond cycle hcycle
            state hstate ⟨witness, hwitness⟩) ∈ region
      else False
  have hstep : ∀ witness ∈ cycle.supportFinset,
      side (cycle witness) = side witness := by
    intro witness hwitness
    have hnext : cycle witness ∈ cycle.supportFinset :=
      cycle.apply_mem_supportFinset.mpr hwitness
    apply propext
    simpa only [side, dite_eq_left hwitness, dite_eq_left hnext,
      supportedFactorStep] using
      (supportedFactorDepartureDart_side_next
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate region hboundary ⟨witness, hwitness⟩).symm
  have hcycleIs : cycle.IsCycle :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).1
  have hconst : side firstWitness.val = side secondWitness.val :=
    value_constant_on_cycle_support cycle hcycleIs side hstep
      firstWitness.property secondWitness.property
  constructor
  · intro h
    have hside : side firstWitness.val := by
      simpa only [side, dite_eq_left firstWitness.property] using h
    rw [hconst] at hside
    simpa only [side, dite_eq_left secondWitness.property] using hside
  · intro h
    have hside : side secondWitness.val := by
      simpa only [side, dite_eq_left secondWitness.property] using h
    rw [← hconst] at hside
    simpa only [side, dite_eq_left firstWitness.property] using hside

/-- A departure dart seeing the selected region side traverses its
row in exactly the endpoint order of the tagged alternating step. -/
theorem supportedFactorDepartureDart_boundaryStartEnd
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle)
    (witness : {witness : _ // witness ∈ cycle.supportFinset})
    (hside : faceSource
      (rowGraphSystem degrees weights code hcode)
      (supportedFactorDepartureDart
        degrees weights code hcode hvertices first second
        hfirst hsecond hweightFirst hweightSecond cycle hcycle
        state hstate witness) ∈ region) :
    let row := alternatingEdge
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond witness.val.val
    faceRegionBoundaryStart
        (rowGraphSystem degrees weights code hcode)
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        region row = witness.val.val.1 ∧
      faceRegionBoundaryEnd
        (rowGraphSystem degrees weights code hcode)
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        region row = (cycle witness.val).val.1 := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let system := rowGraphSystem degrees weights code hcode
  let row := alternatingEdge edges first second
    hfirst hsecond witness.val.val
  let flag := supportedFactorDepartureFlag
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness
  have hrow : row ∈ alternatingFactorEdges edges first second
      hfirst hsecond cycle :=
    supportedFactorDepartureDart_mem_factor
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate witness
  have hsubset : alternatingFactorEdges edges first second
      hfirst hsecond cycle ⊆ first ∆ second :=
    alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle
  have hpair := supportedDifference_row_endpoints
    degrees weights code hcode hvertices first second
    hweightFirst hweightSecond row (hsubset hrow)
  have hwalk := supportedFactorDepartureFlag_spec
    degrees weights code hcode hvertices first second
    hfirst hsecond hweightFirst hweightSecond cycle hcycle
    state hstate witness
  have hnext := alternatingFactorList_next_eq_step
    edges first second hfirst hsecond cycle hcycle state witness.val
    (factorWitness_mem_list degrees weights code hcode hvertices
      first second hfirst hsecond cycle hcycle state hstate witness)
  have hcycleStep :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycle).2
      witness.val witness.property
  rw [hnext, ← hcycleStep] at hwalk
  have hboundaryRow : row ∈ faceRegionBoundaryRows system region := by
    rw [hboundary]
    exact hrow
  have hstartEnd := faceRegionBoundaryStartEnd_of_dartSide
    system (rowGraphSystem_pairing_flag degrees weights code hcode)
    edges region row flag hboundaryRow hside
  dsimp only
  change witness.val.val.1 =
      finCongr hvertices (endpointVertex degrees weights code hcode row flag) ∧
    (cycle witness.val).val.1 =
      finCongr hvertices
        (endpointVertex degrees weights code hcode row
          (Equiv.swap 0 1 flag)) at hwalk
  have hflagCases (value : Fin 2) : value = 0 ∨ value = 1 := by
    fin_cases value <;> simp
  rcases hflagCases flag with hflagZero | hflagOne
  · rw [hflagZero] at hwalk hstartEnd
    simp only [↓reduceIte, Equiv.swap_apply_left] at hwalk hstartEnd
    rw [← hpair.1, ← hpair.2] at hwalk
    exact ⟨hstartEnd.1.trans hwalk.1.symm,
      hstartEnd.2.trans hwalk.2.symm⟩
  · rw [hflagOne] at hwalk hstartEnd
    simp only [Equiv.swap_apply_right] at hwalk
    simp at hstartEnd
    rw [← hpair.1, ← hpair.2] at hwalk
    exact ⟨hstartEnd.1.trans hwalk.1.symm,
      hstartEnd.2.trans hwalk.2.symm⟩

/-- For a planar input, choose the side of the factor's
face-cut boundary so that every ordered departure dart sees a face
inside the selected region. -/
theorem supportedFactor_exists_faceRegion_departureSide
    (hplanar : code.IsPlane) :
    ∃ region : Finset
        (FaceOrbit (rowGraphSystem degrees weights code hcode)),
      faceRegionBoundaryRows
          (rowGraphSystem degrees weights code hcode) region =
            alternatingFactorEdges
              (allMatchingGraphEdges degrees weights code hcode hvertices)
              first second hfirst hsecond cycle ∧
        ∀ witness : {witness : _ // witness ∈ cycle.supportFinset},
          faceSource (rowGraphSystem degrees weights code hcode)
            (supportedFactorDepartureDart
              degrees weights code hcode hvertices first second
              hfirst hsecond hweightFirst hweightSecond cycle hcycle
              state hstate witness) ∈ region := by
  obtain ⟨region, hboundary⟩ :=
    supportedAlternatingFactor_exists_faceRegion_boundaryRows_allComponents
      degrees weights code hcode hvertices hplanar
      first second hfirst hsecond hweightFirst hweightSecond
      cycle hcycle
  let baseWitness : {witness : _ // witness ∈ cycle.supportFinset} :=
    ⟨state, hstate⟩
  by_cases hbase :
      faceSource (rowGraphSystem degrees weights code hcode)
        (supportedFactorDepartureDart
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate baseWitness) ∈ region
  · refine ⟨region, hboundary, ?_⟩
    intro witness
    exact (supportedFactorDepartureDart_side_constant
      degrees weights code hcode hvertices first second
      hfirst hsecond hweightFirst hweightSecond cycle hcycle
      state hstate region hboundary baseWitness witness).mp hbase
  · refine ⟨faceRegionComplement
        (rowGraphSystem degrees weights code hcode) region, ?_, ?_⟩
    · rw [faceRegionBoundaryRows_complement]
      exact hboundary
    · intro witness
      have hnot :
          faceSource (rowGraphSystem degrees weights code hcode)
            (supportedFactorDepartureDart
              degrees weights code hcode hvertices first second
              hfirst hsecond hweightFirst hweightSecond cycle hcycle
              state hstate witness) ∉ region := by
        intro hmem
        exact hbase ((supportedFactorDepartureDart_side_constant
          degrees weights code hcode hvertices first second
          hfirst hsecond hweightFirst hweightSecond cycle hcycle
          state hstate region hboundary baseWitness witness).mpr hmem)
      simpa only [faceRegionComplement, Finset.mem_sdiff,
        Finset.mem_univ, true_and] using hnot

end
end SymPlGH.Problem.Matching
