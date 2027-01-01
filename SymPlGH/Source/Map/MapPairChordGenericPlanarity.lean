module

public import SymPlGH.Source.Map.MapPairChordJoinRotation

/-!
Attaching a two-edge path at distinct corners of a common face keeps a map planar.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- A two-edge path attached at distinct corners of a common face
preserves planarity of the host map. -/
theorem pairChordJoinedMap_isPlanar
    (host : MapCode) (hhost : host.IsPlanar)
    (first second : Fin host.dartCount)
    (hdistinct : second ≠ first)
    (hsameFace :
      (host.facePermutation hhost.1).SameCycle
        (host.rotation second) (host.rotation first)) :
    (host.pairChordJoinedMap first second).IsPlanar := by
  exact host.disjointSum_twoCornerJoins_isPlanar pairChordPath
    hhost pairChordPath_isPlanar
    first second pairChordPath.firstLeaf pairChordPath.secondLeaf
    hdistinct pairChordPath_leaves_distinct
    hsameFace pairChordPath_leaves_sameFace
    pairChordPath_leaves_separateVertices

end SymPlGH.Source.MapCode
