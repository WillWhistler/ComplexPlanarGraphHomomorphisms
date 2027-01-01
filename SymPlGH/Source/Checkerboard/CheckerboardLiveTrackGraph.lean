module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackSteiner

/-!
# The live track carrier of a checkerboard prefix

The two retained half-edges at each chart attach to the live
primal trees. Its black host track attaches to the live dual tree.
Every live tree uses exactly the original forest edges required
by its active terminals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}

abbrev CheckerboardLiveTrackGraph.p := source.rotationPermutation well
open CheckerboardLiveTrackGraph
abbrev CheckerboardLiveTrackGraph.q := current.rotationPermutation valid
abbrev CheckerboardLiveTrackGraph.oldFace := @p source well * source.pairingPermutation well
abbrev CheckerboardLiveTrackGraph.newFace := @q current valid * current.pairingPermutation valid
abbrev CheckerboardLiveTrackGraph.G := source.checkerboardTrackGraph well

/-- Original vertex ends of every retained dart of one current vertex. -/
def checkerboardLiveVertexTerminals (origin : Fin current.dartCount → Fin source.dartCount)
    (v : OrbitQuotient (@q current valid)) : Set (OrbitQuotient (@p source well)) :=
  {u | ∃ d : Fin current.dartCount, (⟦d⟧ : OrbitQuotient (@q current valid)) = v ∧ u = ⟦origin d⟧}

/-- Original face ends of the black host spokes at one current face. -/
def checkerboardLiveFaceTerminals (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (f : OrbitQuotient (@newFace current valid)) : Set (OrbitQuotient (@oldFace source well)) :=
  {u | ∃ d : Fin current.dartCount, colour.faceColour d = true ∧
    (⟦d⟧ : OrbitQuotient (@newFace current valid)) = f ∧ u = ⟦origin d⟧}

variable (origin : Fin current.dartCount → Fin source.dartCount)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (history : List NumericCheckerboardEdit)

/-- The primal Steiner tree of the original map carrying a current vertex orbit. -/
def checkerboardLiveVertexTree (v : OrbitQuotient (@q current valid)) : SelectedSubgraph (@G source well) :=
  checkerboardPrimalSteinerTree well (source.checkerboardPrimalEdges history)
    (checkerboardLiveVertexTerminals (well := well) origin v)

/-- The dual Steiner tree of the original map carrying a current face orbit. -/
def checkerboardLiveFaceTree (f : OrbitQuotient (@newFace current valid)) : SelectedSubgraph (@G source well) :=
  checkerboardDualSteinerTree well (source.checkerboardDualEdges history)
    (checkerboardLiveFaceTerminals (well := well) origin colour f)

/-- The union of the literal live vertex trees, the retained
three-spoke charts, and the live black host trees. -/
def checkerboardLiveTrackGraph : SelectedSubgraph (@G source well) :=
  checkerboardTrackSubgraph well
    (checkerboardChartTracks origin colour ∪
      ({a | ∃ v, a ∈ (checkerboardLiveVertexTree (well := well) (valid := valid) origin history v).edges} ∪
        {a | ∃ f, a ∈ (checkerboardLiveFaceTree (well := well) origin colour history f).edges}))
    ({x | ∃ v, x ∈ (checkerboardLiveVertexTree (well := well) (valid := valid) origin history v).vertices} ∪
      {x | ∃ f, x ∈ (checkerboardLiveFaceTree (well := well) origin colour history f).vertices})

/-- The vertex track of each live dart lies in the live track graph. -/
theorem checkerboardLiveTrackGraph_chart (d : Fin current.dartCount) :
    (Sum.inl (origin d) : source.CheckerboardTrack) ∈
      (checkerboardLiveTrackGraph (well := well) origin colour history).edges ∧
    (Sum.inr (origin (checkerboardHostDart colour d)) : source.CheckerboardTrack) ∈
      (checkerboardLiveTrackGraph (well := well) origin colour history).edges :=
  ⟨Or.inl (Or.inl ⟨d,rfl⟩),Or.inl (Or.inr ⟨d,rfl⟩)⟩

variable {state : NumericCheckerboardScheduleState}
  (read : source.CheckerboardForestRead well state current valid origin)

include read in
/-- The terminals of each live vertex are connected in the live track graph. -/
theorem CheckerboardForestRead.vertexTerminals_connected (v : OrbitQuotient (@q current valid)) :
    ∀ a ∈ checkerboardLiveVertexTerminals (well := well) origin v,
      ∀ b ∈ checkerboardLiveVertexTerminals (well := well) origin v,
    NamedEdgeConnected (source.checkerboardEdgeSource (@p source well))
      (source.checkerboardEdgeTarget (@p source well)) (source.checkerboardPrimalEdges state.2) a b := by
  rintro _ ⟨d,classD,rfl⟩ _ ⟨e,classE,rfl⟩
  exact (read.primal.reads d e).mp (Quotient.exact (classD.trans classE.symm))

end SymPlGH.Source.MapCode
