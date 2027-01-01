module

public import SymPlGH.Diagram.CodeClosedEdgeCutRegluePairing
public import SymPlGH.Source.Substitution.RotationSplice

/-!
# Rotation preservation under a closed-edge cut and re-glue

Every old flag of a closed code is a vertex port. The canonical pair
glue deletes only the two fresh boundary flags, so its survivor rotation
on old ports is precisely the original vertex rotation.
-/

@[expose] public section

namespace SymPlGH.Source.ShapeCode

open SymPlGH.Diagram
open SymPlGH.Diagram.ShapeCode

private theorem oldSurvivor_eq_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    cutOldSurvivor code selected (code.portFlag vertex port) =
      portFlagPairSurvivor (code.cutEdge selected)
        (code.cutEdge_wellFormed hwell selected)
        (cutFreshZero code selected) (cutFreshOne code selected)
        vertex port := by
  apply Subtype.ext
  rfl

/-- Canonical rotation of the re-glued code agrees with the old
rotation under the exact old-flag numbering equivalence. -/
theorem cutReglue_rotation_commutes
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (selected flag : Fin code.flag_count) :
    canonicalRotation (cutReglue code hwell selected)
        (cutReglue_wellFormed code hwell selected)
        (cutReglueFlagEquiv code hwell selected flag) =
      cutReglueFlagEquiv code hwell selected
        (canonicalRotation code hwell flag) := by
  cases hattach : code.attach flag with
  | inr boundary =>
      exact (Fin.cast hclosed boundary).elim0
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwell.portFlag_complete vertex flag hattach
      subst flag
      let cut := code.cutEdge selected
      let hcut := code.cutEdge_wellFormed hwell selected
      let b0 := cutFreshZero code selected
      let b1 := cutFreshOne code selected
      let hb := cutFreshZero_ne_one code selected
      let e := cutReglueFlagEquiv code hwell selected
      let next := (finRotate (code.arity vertex)).symm port
      have hglue :
          canonicalRotation (cutReglue code hwell selected)
            (cutReglue_wellFormed code hwell selected)
            (cut.survivingFlagEquiv hcut b0 b1 hb
              (portFlagPairSurvivor cut hcut b0 b1 vertex port)) =
          cut.survivingFlagEquiv hcut b0 b1 hb
            (Permutation.erasePair
              (canonicalRotation cut hcut)
              (cut.boundaryFlag b0) (cut.boundaryFlag b1)
              (cut.selectedBoundaryFlags_ne hcut b0 b1 hb)
              (portFlagPairSurvivor cut hcut b0 b1 vertex port)) := by
        exact gluePair_rotation_intertwines_erasePair
          cut hcut b0 b1 hb _
      have hrotPort := erasePair_canonicalRotation_port
        cut hcut b0 b1 hb vertex port
      have hfinal := hglue.trans
        (congrArg (cut.survivingFlagEquiv hcut b0 b1 hb) hrotPort)
      have hleft : e (code.portFlag vertex port) =
          cut.survivingFlagEquiv hcut b0 b1 hb
            (portFlagPairSurvivor cut hcut b0 b1 vertex port) := by
        rw [cutReglueFlagEquiv_eq_survivor
          code hwell selected (code.portFlag vertex port)]
        rw [oldSurvivor_eq_port code hwell selected vertex port]
      have hright : e (code.portFlag vertex next) =
          cut.survivingFlagEquiv hcut b0 b1 hb
            (portFlagPairSurvivor cut hcut b0 b1 vertex next) := by
        rw [cutReglueFlagEquiv_eq_survivor
          code hwell selected (code.portFlag vertex next)]
        rw [oldSurvivor_eq_port code hwell selected vertex next]
      rw [hleft]
      rw [canonicalRotation_port]
      rw [hright]
      exact hfinal

end SymPlGH.Source.ShapeCode
