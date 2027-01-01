module

public import SymPlGH.Source.Map.MapFaceCycleIterate

/-!
# Same-face corners selected by an adjacent right-port sector

For consecutive darts at a right vertex, the face bordering their
sector reaches the left endpoint of the first edge and then the
successor corner of the second edge. Thus a pair-chord insertion uses
the predecessor corner at the first left endpoint and the current
corner at the second endpoint. Inserting after both old edge darts is
not automatically planar, for example on opposite sides of a cycle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source

/-- The two-step face walk around a right-vertex sector. The premise
`rotation firstRight = secondRight` fixes the cyclic direction. -/
theorem adjacentRightSector_faceWalk
    (host : MapCode) (hwell : host.WellFormed)
    (firstRight secondRight : Fin host.dartCount)
    (hadjacent : host.rotation firstRight = secondRight) :
    (host.faceRotation^[2]) (host.pairing firstRight) =
      host.rotation (host.pairing secondRight) := by
  have hfirst : host.faceRotation (host.pairing firstRight) =
      secondRight := by
    change host.rotation (host.pairing
      (host.pairing firstRight)) = secondRight
    rw [hwell.2.1 firstRight]
    exact hadjacent
  change host.faceRotation
    (host.faceRotation (host.pairing firstRight)) = _
  rw [hfirst]
  rfl

/-- The face certificate in the form consumed by a physical
pair-chord insertion. The first selected corner precedes its old
left dart, while the second selected corner is that old left dart. -/
theorem adjacentRightSector_sameFace_of_selectedCorners
    (host : MapCode) (hwell : host.WellFormed)
    (firstRight secondRight firstCorner secondCorner :
      Fin host.dartCount)
    (hadjacent : host.rotation firstRight = secondRight)
    (hfirst : host.rotation firstCorner =
      host.pairing firstRight)
    (hsecond : secondCorner = host.pairing secondRight) :
    (host.facePermutation hwell).SameCycle
      (host.rotation secondCorner)
      (host.rotation firstCorner) := by
  rw [hfirst, hsecond]
  exact (host.sameFace_of_faceRotation_iterate hwell 2
    (host.pairing firstRight)
    (host.rotation (host.pairing secondRight))
    (adjacentRightSector_faceWalk host hwell firstRight
      secondRight hadjacent)).symm

end SymPlGH.Bridge
