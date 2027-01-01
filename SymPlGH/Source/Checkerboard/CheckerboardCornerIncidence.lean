module

public import SymPlGH.Source.Checkerboard.CheckerboardChartFaceOrbits
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents
public import SymPlGH.Source.NamedEdgeForest
public import SymPlGH.Source.FiniteRelationBridge
public import SymPlGH.Source.Checkerboard.CheckerboardTrackSeparation
public import SymPlGH.Source.Numeric.NumericCheckerboardForestDisjoint
/-!
# Physical black-corner incidences in the original tracks

A black corner is named by the outgoing dart of the black face.
Its primal and face tracks meet at the original edge midpoint.
Using these two tracks connects the root to its ordered host slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

abbrev CheckerboardCornerIncidence.vertex := current.rotationPermutation valid
open CheckerboardCornerIncidence
abbrev CheckerboardCornerIncidence.face := @vertex current valid * current.pairingPermutation valid

/-- Black corners: the darts on faces of the black colour. -/
abbrev CheckerboardBlackCorner := FaceDartOfColour colour.faceColour true

variable (origin : Fin current.dartCount → Fin source.dartCount)

/-- The two exact original tracks of a single black-corner incidence. -/
def checkerboardCornerTracks : Set source.CheckerboardTrack :=
  Set.range (fun d : CheckerboardBlackCorner colour => Sum.inl (origin d.val)) ∪
    Set.range (fun d : CheckerboardBlackCorner colour => Sum.inr (origin d.val))

variable {state : NumericCheckerboardScheduleState}

abbrev CheckerboardCornerIncidence.tracks := source.checkerboardTrackGraph well

/-- Keep the original root and host trees and exactly their physical
incidences. Midpoints belonging to a black host are still explicit. -/
def checkerboardPhysicalTrackGraph : SelectedSubgraph (@tracks source well) :=
  checkerboardTrackSubgraph well
    (checkerboardCornerTracks colour origin ∪
      ({a | ∃ v, a ∈ (checkerboardLiveVertexTree (well := well) (valid := valid) origin state.2 v).edges} ∪
        {a | ∃ f, a ∈ (checkerboardLiveFaceTree (well := well) origin colour state.2 f).edges}))
    ({x | ∃ v, x ∈ (checkerboardLiveVertexTree (well := well) (valid := valid) origin state.2 v).vertices} ∪
      {x | ∃ f, x ∈ (checkerboardLiveFaceTree (well := well) origin colour state.2 f).vertices})

/-- The two selected physical tracks really connect the original
terminal of this root tree to the original terminal of this host. -/
theorem checkerboardPhysicalTrackGraph_corner (d : CheckerboardBlackCorner colour) :
    let G := checkerboardPhysicalTrackGraph (well := well) (state := state) colour origin
    let root := checkerboardLiveVertexTree (well := well) origin state.2 (⟦d.val⟧ : OrbitQuotient (@vertex current valid))
    let host := checkerboardLiveFaceTree (well := well) origin colour state.2 (⟦d.val⟧ : OrbitQuotient (@face current valid))
    source.checkerboardVertexPoint well (origin d.val) ∈ root.vertices ∧
    source.checkerboardFacePoint well (origin d.val) ∈ host.vertices ∧
    G.Reachable (source.checkerboardVertexPoint well (origin d.val))
      (source.checkerboardFacePoint well (origin d.val)) := by
  dsimp only
  refine ⟨Or.inl ⟨⟦origin d.val⟧,⟨d.val,rfl,rfl⟩,rfl⟩,
    Or.inl ⟨⟦origin d.val⟧,⟨d.val,d.property,rfl,rfl⟩,rfl⟩, ?_⟩
  let G := checkerboardPhysicalTrackGraph (well := well) (state := state) colour origin
  have first : G.Reachable (source.checkerboardVertexPoint well (origin d.val))
      (source.checkerboardMidpoint well (origin d.val)) :=
    .forward (Sum.inl (origin d.val) : source.CheckerboardTrack) (Or.inl (Or.inl ⟨d,rfl⟩))
  have last : G.Reachable (source.checkerboardMidpoint well (origin d.val))
      (source.checkerboardFacePoint well (origin d.val)) :=
    .forward (Sum.inr (origin d.val) : source.CheckerboardTrack) (Or.inl (Or.inr ⟨d,rfl⟩))
  exact .trans first last

/-- The endpoints of the numbered corner lie in the corresponding
original forest classes of the live prefix. -/
theorem CheckerboardForestRead.cornerIncidence
    (read : source.CheckerboardForestRead well state current valid origin)
    (d : CheckerboardBlackCorner colour) :
    checkerboardPrimalPointComponent well (source.checkerboardPrimalEdges state.2)
        (source.checkerboardVertexPoint well (origin d.val)) = some (read.primal.componentEmbedding ⟦d.val⟧) ∧
    checkerboardDualPointComponent well (source.checkerboardDualEdges state.2)
        (source.checkerboardFacePoint well (origin d.val)) = some (read.dual.componentEmbedding ⟦d.val⟧) := by
  have original := checkerboardPhysicalTrackGraph_corner (well := well) (state := state) colour origin d
  exact ⟨read.liveVertexTree_component _ _ original.1,read.liveFaceTree_component colour _ _ original.2.1⟩

end SymPlGH.Source.MapCode
