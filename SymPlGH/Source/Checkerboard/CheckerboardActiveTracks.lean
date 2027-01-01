module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackGraph
public import SymPlGH.Source.Checkerboard.CheckerboardForestOrbitEquiv
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests

/-!
# Tracks incident with each retained physical edge

Both primal half-edges and both original face sides of each current
edge retain their original addresses. The live chart uses the half-edges
and exactly the side that is black in the current map.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}

/-- The current dart on the black side of a physical edge. -/
def checkerboardHostDart (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (d : Fin current.dartCount) : Fin current.dartCount :=
  if colour.faceColour d then d else current.pairing d

/-- The original representatives of the currently retained edges. -/
def checkerboardActiveOriginalEdges (well : source.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) : Set source.CanonicalEdgeDart :=
  Set.range (fun d => source.checkerboardEdgeName well (origin d))

/-- These are the actual three spokes at every retained chart. -/
def checkerboardChartTracks (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring) :
    Set source.CheckerboardTrack :=
  Set.range (fun d => Sum.inl (origin d)) ∪
    Set.range (fun d => Sum.inr (origin (checkerboardHostDart colour d)))

/-- The chart tracks are named by the original darts. -/
theorem checkerboardChartTracks_name (well : source.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    {arc : source.CheckerboardTrack} (live : arc ∈ checkerboardChartTracks origin colour) :
    source.checkerboardTrackEdgeName well arc ∈ checkerboardActiveOriginalEdges well origin := by
  rcases live with ⟨d,rfl⟩ | ⟨d,rfl⟩
  · exact ⟨d,rfl⟩
  · exact ⟨checkerboardHostDart colour d,rfl⟩

variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
