module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverPlaneMap
public import SymPlGH.Source.Map.MapVertexDartTransfer
public import SymPlGH.Source.Map.MapVertexCornerJoinSameFacePlanar
public import SymPlGH.Source.Map.MapVertexCornerJoinDifferentComponents
public import SymPlGH.Source.Map.MapDisjointSumComponents

/-!
# Four-contact map splice for one-in-three crossover

The fixed crossover is a **closed** 72-dart incidence graph with four
degree-two variable contacts. A formula splice retains all old edges:
it moves two selected old occurrence darts to the gadget's new-variable
contacts `x'`,`y'`, and merges the gadget's `x`,`y` contact rotations
with the old variables. Edge pairing never changes.

This file states the actual map operation. Its planarity theorem has
local corridor certificates for the three attachments after the first
cross-component attachment. A strip embedding can supply those
certificates; arbitrary host planarity alone cannot.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 4096

private theorem disjointSum_isPlanar
    (left right : MapCode)
    (hleft : left.IsPlanar) (hright : right.IsPlanar) :
    (left.disjointSum right).IsPlanar := by
  have hsum : (left.disjointSum right).WellFormed :=
    left.disjointSum_wellFormed right hleft.1 hright.1
  apply ((left.disjointSum right).isPlanar_iff_componentEulerMeasure_eq_zero hsum).mpr
  have hl := (left.isPlanar_iff_componentEulerMeasure_eq_zero hleft.1).mp hleft
  have hr := (right.isPlanar_iff_componentEulerMeasure_eq_zero hright.1).mp hright
  unfold MapCode.componentEulerMeasure at hl hr ⊢
  rw [left.disjointSum_componentCount right hleft.1 hright.1,
    left.disjointSum_eulerCharacteristic right hleft.1 hright.1]
  omega

/-- Numbered old-variable and old-clause occurrence sites. The two
occurrence darts will move to the fixed crossover's `x'`,`y'` vertex
cycles; the two old-variable darts will merge with its `x`,`y` cycles. -/
structure CrossoverFourContactSites (host : MapCode) where
  oldX : Fin host.dartCount
  oldY : Fin host.dartCount
  occurrenceX : Fin host.dartCount
  occurrenceY : Fin host.dartCount
  predecessorX : Fin host.dartCount
  predecessorY : Fin host.dartCount

namespace CrossoverFourContactSites

variable {host : MapCode} (sites : CrossoverFourContactSites host)

/-- The old host occupies the first dart interval. -/
def oldDart (_sites : CrossoverFourContactSites host)
    (dart : Fin host.dartCount) :
    Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inl dart)

/-- Fixed crossover contact darts, numbered in the second interval. -/
def cellDart (_sites : CrossoverFourContactSites host)
    (dart : Fin 72) :
    Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inr dart)

/-- The disjoint sum of the host and the crossover incidence map. -/
def before (_sites : CrossoverFourContactSites host) : MapCode :=
  host.disjointSum oneInThreeCrossoverIncidenceCode

/-- Move the selected first old clause occurrence to contact `x'`. -/
def afterFirstOccurrence (sites : CrossoverFourContactSites host) : MapCode :=
  sites.before.transferVertexDart
    (sites.oldDart sites.predecessorX)
    (sites.oldDart sites.occurrenceX)
    (sites.cellDart 25)

/-- Move the second old clause occurrence to contact `y'`. -/
def afterSecondOccurrence (sites : CrossoverFourContactSites host) : MapCode :=
  sites.afterFirstOccurrence.transferVertexDart
    (sites.oldDart sites.predecessorY)
    (sites.oldDart sites.occurrenceY)
    (sites.cellDart 43)

/-- Identify gadget contact `x` with the old `x` variable. -/
def afterOldX (sites : CrossoverFourContactSites host) : MapCode :=
  sites.afterSecondOccurrence.joinVertexCorners
    (sites.oldDart sites.oldX) (sites.cellDart 1)

/-- The literal four-contact map splice. -/
def splice (sites : CrossoverFourContactSites host) : MapCode :=
  sites.afterOldX.joinVertexCorners
    (sites.oldDart sites.oldY) (sites.cellDart 7)

/-- Splicing a crossover cell adds 72 darts. -/
@[simp] theorem splice_dartCount :
    sites.splice.dartCount = host.dartCount + 72 := rfl

/-- Planarity data for the physical four-contact attachment. The
first attachment joins separate host and cell components. The later
three attachments require corridors in the stated intermediate maps.
The displayed predecessor rows ensure that each old clause occurrence
is detached from its current old-variable rotation. -/
structure PlanarCorridors where
  predecessorX :
    sites.before.rotation (sites.oldDart sites.predecessorX) =
      sites.oldDart sites.occurrenceX
  first_separated :
    let split := sites.before.detachVertexDart
      (sites.oldDart sites.predecessorX)
      (sites.oldDart sites.occurrenceX)
    ∃ hsplit : split.WellFormed,
      ¬ (split.componentPermutationSystem hsplit).Connected
        (split.rotation (sites.oldDart sites.occurrenceX))
        (split.rotation (sites.cellDart 25))
  predecessorY :
    sites.afterFirstOccurrence.rotation
      (sites.oldDart sites.predecessorY) =
      sites.oldDart sites.occurrenceY
  secondSameFace :
    let split := sites.afterFirstOccurrence.detachVertexDart
      (sites.oldDart sites.predecessorY)
      (sites.oldDart sites.occurrenceY)
    ∃ hsplit : split.WellFormed,
      (split.facePermutation hsplit).SameCycle
        (split.rotation (sites.oldDart sites.occurrenceY))
        (split.rotation (sites.cellDart 43))
  oldXSameFace :
    ∃ hwell : sites.afterSecondOccurrence.WellFormed,
      (¬ (sites.afterSecondOccurrence.rotationPermutation hwell).SameCycle
        (sites.oldDart sites.oldX) (sites.cellDart 1)) ∧
      (sites.afterSecondOccurrence.facePermutation hwell).SameCycle
        (sites.afterSecondOccurrence.rotation (sites.oldDart sites.oldX))
        (sites.afterSecondOccurrence.rotation (sites.cellDart 1))
  oldYSameFace :
    ∃ hwell : sites.afterOldX.WellFormed,
      (¬ (sites.afterOldX.rotationPermutation hwell).SameCycle
        (sites.oldDart sites.oldY) (sites.cellDart 7)) ∧
      (sites.afterOldX.facePermutation hwell).SameCycle
        (sites.afterOldX.rotation (sites.oldDart sites.oldY))
        (sites.afterOldX.rotation (sites.cellDart 7))

end CrossoverFourContactSites

end SymPlGH.Problem
