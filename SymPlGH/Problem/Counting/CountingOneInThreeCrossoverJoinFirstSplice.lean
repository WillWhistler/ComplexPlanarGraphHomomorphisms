module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverFourContactSplice
public import SymPlGH.Source.Map.MapDisjointSumJoin

/-!
# Join-first four-contact crossover splice

The old variable may have only its selected occurrence. Attach the
gadget input contacts to the old variable cycles before moving those
selected darts to the gadget output contacts. This retains a nonempty
old-variable vertex even in the singleton case.

The first join is planar across the two disjoint components. Three
subsequent same-face corridor resources remain explicit.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 4096

/-- Two old occurrence darts and their stage-specific predecessor darts.
A predecessor can be a gadget dart after the input contacts are joined. -/
structure CrossoverJoinFirstSites (host : MapCode) where
  occurrenceX : Fin host.dartCount
  occurrenceY : Fin host.dartCount
  predecessorX : Fin (host.dartCount + 72)
  predecessorY : Fin (host.dartCount + 72)

namespace CrossoverJoinFirstSites

variable {host : MapCode} (sites : CrossoverJoinFirstSites host)

/-- A host dart in the disjoint sum. -/
def oldDart (_sites : CrossoverJoinFirstSites host)
    (dart : Fin host.dartCount) : Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inl dart)

/-- A crossover dart in the disjoint sum. -/
def cellDart (_sites : CrossoverJoinFirstSites host)
    (dart : Fin 72) : Fin (host.dartCount + 72) :=
  finSumFinEquiv (Sum.inr dart)

/-- The disjoint sum of the host and the crossover incidence map. -/
def before (_sites : CrossoverJoinFirstSites host) : MapCode :=
  host.disjointSum oneInThreeCrossoverIncidenceCode

/-- The map after joining the `x` input corners. -/
def afterInputX (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.before.joinVertexCorners
    (sites.oldDart sites.occurrenceX) (sites.cellDart 61)

/-- The map after also joining the `y` input corners. -/
def afterInputY (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.afterInputX.joinVertexCorners
    (sites.oldDart sites.occurrenceY) (sites.cellDart 7)

/-- The map after also transferring the `x` output dart. -/
def afterOutputX (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.afterInputY.transferVertexDart
    sites.predecessorX (sites.oldDart sites.occurrenceX)
    (sites.cellDart 25)

/-- The spliced map, after transferring both output darts. -/
def splice (sites : CrossoverJoinFirstSites host) : MapCode :=
  sites.afterOutputX.transferVertexDart
    sites.predecessorY (sites.oldDart sites.occurrenceY)
    (sites.cellDart 43)

/-- Splicing a crossover cell adds 72 darts. -/
@[simp] theorem splice_dartCount :
    sites.splice.dartCount = host.dartCount + 72 := rfl

/-- Exact geometric resources for the remaining three attachments.
Distinct sites align this map operation with the two-site formula splice. -/
structure PlanarCorridors where
  occurrencesDistinct : sites.occurrenceX ≠ sites.occurrenceY
  secondInput :
    ∃ hwell : sites.afterInputX.WellFormed,
      (¬ (sites.afterInputX.rotationPermutation hwell).SameCycle
        (sites.oldDart sites.occurrenceY) (sites.cellDart 7)) ∧
      (sites.afterInputX.facePermutation hwell).SameCycle
        (sites.afterInputX.rotation (sites.oldDart sites.occurrenceY))
        (sites.afterInputX.rotation (sites.cellDart 7))
  predecessorX :
    sites.afterInputY.rotation sites.predecessorX =
      sites.oldDart sites.occurrenceX
  firstOutput :
    let split := sites.afterInputY.detachVertexDart
      sites.predecessorX (sites.oldDart sites.occurrenceX)
    ∃ hwell : split.WellFormed,
      (split.facePermutation hwell).SameCycle
        (split.rotation (sites.oldDart sites.occurrenceX))
        (split.rotation (sites.cellDart 25))
  predecessorY :
    sites.afterOutputX.rotation sites.predecessorY =
      sites.oldDart sites.occurrenceY
  secondOutput :
    let split := sites.afterOutputX.detachVertexDart
      sites.predecessorY (sites.oldDart sites.occurrenceY)
    ∃ hwell : split.WellFormed,
      (split.facePermutation hwell).SameCycle
        (split.rotation (sites.oldDart sites.occurrenceY))
        (split.rotation (sites.cellDart 43))

end CrossoverJoinFirstSites

end SymPlGH.Problem
