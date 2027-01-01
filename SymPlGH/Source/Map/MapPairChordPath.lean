module

public import SymPlGH.Source.Map.MapDisjointTwoCornerPlanar

/-!
# A two-edge path used as a binary incidence vertex

The middle degree-two vertex carries a binary pair tensor.  The two
rotation-fixed endpoints are the ports attached to existing variable
vertices.  The map is a plane tree with one face.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- The four darts of a path with two edges and a central degree-two
vertex: edge pairs are `0-1` and `2-3`, and the central right-side
rotation is `1-3`. -/
def pairChordPath : MapCode where
  dartCount := 4
  rotation := fun dart =>
    if dart = 1 then 3 else if dart = 3 then 1 else dart
  pairing := fun dart =>
    if dart = 0 then 1 else if dart = 1 then 0 else
      if dart = 2 then 3 else 2

/-- The first leaf dart of the two-edge path. -/
def pairChordPath.firstLeaf : Fin pairChordPath.dartCount := ⟨0, by decide⟩
/-- The second leaf dart of the two-edge path. -/
def pairChordPath.secondLeaf : Fin pairChordPath.dartCount := ⟨2, by decide⟩

/-- The pair chord path is planar. -/
theorem pairChordPath_isPlanar : pairChordPath.IsPlanar := by decide

/-- The two leaves of the pair chord path are distinct. -/
theorem pairChordPath_leaves_distinct :
    pairChordPath.secondLeaf ≠ pairChordPath.firstLeaf := by
  decide +kernel

/-- The rotations of the two leaves of the chord path lie on a common face. -/
theorem pairChordPath_leaves_sameFace :
    (pairChordPath.facePermutation pairChordPath_isPlanar.1).SameCycle
      (pairChordPath.rotation pairChordPath.secondLeaf)
      (pairChordPath.rotation pairChordPath.firstLeaf) := by
  decide +kernel

/-- The two leaves of the chord path lie at different vertices. -/
theorem pairChordPath_leaves_separateVertices :
    ¬(pairChordPath.rotationPermutation pairChordPath_isPlanar.1).SameCycle
      pairChordPath.secondLeaf
      (pairChordPath.rotation pairChordPath.firstLeaf) := by
  decide +kernel

end SymPlGH.Source.MapCode
