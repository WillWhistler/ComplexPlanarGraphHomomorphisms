module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationNew
public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect

/-!
# Left-port readout of a canonical public map

An even physical dart is the left side of an edge. When an ordered
RawCode rotation matches its rows, its numeric successor is twice the
edge named by the next port of that same row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- The complete numeric map table at an explicitly named left port
is the next edge in that ordered row. -/
theorem markerMapNumericTables_toMapCode_left_port
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (row : Fin code.left.length)
    (port : Fin (code.left.get row).ports.length) :
    (markerMapNumericTables (toMapCode code rotation)).1[
      2 * ((code.left.get row).ports.get port).val]? =
      some (2 * ((code.left.get row).nextPort port).val) := by
  let edge := (code.left.get row).ports.get port
  have hindex : 2 * edge.val < code.edgeCount * 2 := by
    have h := edge.isLt
    omega
  have hdart : (⟨2 * edge.val, hindex⟩ :
      Fin (code.edgeCount * 2)) = dartEquiv code (edge, false) := by
    apply Fin.ext
    simp [dartEquiv_rank, dartRank]
  have hrotate := hrotation.1
    (code.left.get row) (List.get_mem code.left row) port
  change (markerMapNumericTables (toMapCode code rotation)).1[
    2 * edge.val]? = _
  rw [show (markerMapNumericTables (toMapCode code rotation)).1[
      2 * edge.val]? =
        some ((toMapCode code rotation).rotation
          ⟨2 * edge.val, hindex⟩).val from by
    simp [markerMapNumericTables, hindex]]
  change some ((transportPerm (dartEquiv code) rotation)
    ⟨2 * edge.val, hindex⟩).val = _
  rw [hdart]
  change some (dartEquiv code
    (rotation ((dartEquiv code).symm
      (dartEquiv code (edge, false))))).val = _
  rw [Equiv.symm_apply_apply]
  change rotation (edge, false) =
    ((code.left.get row).nextPort port, false) at hrotate
  rw [hrotate]
  simp [dartEquiv_rank, dartRank]

end SymPlGH.Bridge
