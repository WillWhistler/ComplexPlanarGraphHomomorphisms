module

public import SymPlGH.Source.Map.MapMarkerLeafAttachment
public import SymPlGH.Problem.Planar.PlanarPottsPendantMapCode

/-!
# Common numbered pendant-edge operation

The marker-leaf surgery used for Boolean CSP incidence and the numeric
pendant-edge operation used by the Potts compiler are the same map on the
same dart numbers. This permits their table writer to be
reused for costed marker insertion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Problem

/-- Disjoint addition of the one-edge marker has the same rotation
table as the numeric pendant construction before splicing. -/
theorem markerDisjoint_rotation_eq_appended (code : MapCode) :
    (code.disjointSum MapCode.markerEdgeMap).rotation =
      appendedRotation code := by
  change MapCode.sumAction code.rotation id = appendedRotation code
  rfl

/-- The old pairing and the new transposed marker pair agree exactly
with the numeric pendant table. -/
theorem markerDisjoint_pairing_eq_appended (code : MapCode) :
    (code.disjointSum MapCode.markerEdgeMap).pairing =
      appendedPairing code := by
  have hmarker : MapCode.markerEdgeMap.pairing =
      Equiv.swap (0 : Fin 2) 1 := by
    funext point
    fin_cases point <;> simp [MapCode.markerEdgeMap]
  change MapCode.sumAction code.pairing
    MapCode.markerEdgeMap.pairing = appendedPairing code
  rw [hmarker]
  rfl

/-- Attaching the marker after an old dart literally equals the
numeric pendant construction, including its rotation and pairing. -/
theorem markerLeaf_eq_pendantMapCode
    (code : MapCode) (site : Fin code.dartCount) :
    code.attachMarkerLeaf site = pendantMapCode code site := by
  have hrot := markerDisjoint_rotation_eq_appended code
  have hpair := markerDisjoint_pairing_eq_appended code
  have hsite : (code.disjointSum MapCode.markerEdgeMap).rotation
      (finSumFinEquiv (Sum.inl site)) =
      finSumFinEquiv (Sum.inl (code.rotation site)) :=
    code.disjointSum_rotation_left MapCode.markerEdgeMap site
  have hnear : (code.disjointSum MapCode.markerEdgeMap).rotation
      (finSumFinEquiv (Sum.inr (0 : Fin 2))) =
      finSumFinEquiv (Sum.inr (0 : Fin 2)) :=
    code.disjointSum_rotation_right MapCode.markerEdgeMap (0 : Fin 2)
  unfold MapCode.attachMarkerLeaf pendantMapCode MapCode.joinVertexCorners
    MapCode.disjointSum
  congr 1
  · funext dart
    change (Equiv.swap
      ((code.disjointSum MapCode.markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inl site)))
      ((code.disjointSum MapCode.markerEdgeMap).rotation
        (finSumFinEquiv (Sum.inr (0 : Fin 2))))
      ((code.disjointSum MapCode.markerEdgeMap).rotation dart)) =
        pendantRotation code site dart
    rw [hsite, hnear, hrot]
    rfl

end SymPlGH.Bridge
