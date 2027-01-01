module

public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Core.Finite.FiniteOrderedCupConstraintRank
public import Mathlib.Tactic

/-!
# Finite flag incidence for the network pair complex

Each wire end has two oriented flag-triangle slots. The edge of type
`side` records the wire-label marginal; the other two edge types are
local end and face-corner edges. A corner involution states the extra
face-incidence information that is absent from a bare BLP table.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {v wires n labels corners : ℕ}

/-- A wire, its positive or negative end, and one of its two sides. -/
abbrev FiniteNetworkFlagSlot (wires : ℕ) :=
  Fin wires × Bool × Bool

/-- Local end edges, wire-side label edges, and corner edges. -/
abbrev FiniteNetworkFlagEdge
    (wires n labels corners : ℕ) :=
  (Fin wires × Bool × Fin n) ⊕
    ((Fin wires × Bool × Fin labels) ⊕ (Fin corners × Fin n))

/-- The `false` end is positive and the `true` end negative. -/
def FiniteNetworkBasicLP.endOccurrence
    (D : FiniteNetworkBasicLP v wires n labels)
    (wire : Fin wires) (endSide : Bool) : Fin v :=
  if endSide then D.negativeEnd wire else D.positiveEnd wire

/-- One flag triangle for each tuple at the occurrence of its wire
end, on each of that end's two face sides. -/
abbrev FiniteNetworkFlagTriangle
    (D : FiniteNetworkBasicLP v wires n labels) :=
  { slotTuple : FiniteNetworkFlagSlot wires × Fin n //
      D.occurrence slotTuple.2 =
        D.endOccurrence slotTuple.1.1 slotTuple.1.2.1 }

/-- Label seen at a specified wire end by a local tuple. -/
def FiniteNetworkBasicLP.endLabel
    (D : FiniteNetworkBasicLP v wires n labels)
    (wire : Fin wires) (endSide : Bool) (tuple : Fin n) : Fin labels :=
  if endSide then D.negativeLabel wire tuple
  else D.positiveLabel wire tuple

/-- Orientation of a flag triangle; opposite sides at one end and
opposite ends on one side carry opposite signs. -/
def finiteNetworkFlagSign (endSide faceSide : Bool) : ℚ :=
  if endSide = faceSide then 1 else -1

/-- Explicit corner incidence, pairing each flag slot with the
adjacent slot at the same face corner. The pairing preserves the
occurrence and reverses orientation. -/
structure FiniteNetworkCornerIncidence
    (D : FiniteNetworkBasicLP v wires n labels)
    (corners : ℕ) where
  cornerOf : FiniteNetworkFlagSlot wires → Fin corners
  mate : FiniteNetworkFlagSlot wires → FiniteNetworkFlagSlot wires
  mate_involutive : ∀ slot, mate (mate slot) = slot
  mate_corner : ∀ slot, cornerOf (mate slot) = cornerOf slot
  mate_occurrence : ∀ slot,
    D.endOccurrence (mate slot).1 (mate slot).2.1 =
      D.endOccurrence slot.1 slot.2.1
  mate_sign : ∀ slot,
    finiteNetworkFlagSign (mate slot).2.1 (mate slot).2.2 =
      - finiteNetworkFlagSign slot.2.1 slot.2.2

namespace FiniteNetworkCornerIncidence

/-- The three edge maps of the finite flag-triangle incidence. -/
def triangleEdges
    (D : FiniteNetworkBasicLP v wires n labels)
    (I : FiniteNetworkCornerIncidence D corners) :
    FiniteOrderedTriangleEdges
      (FiniteNetworkFlagEdge wires n labels corners)
      (FiniteNetworkFlagTriangle D) where
  edge01 slotTuple :=
    Sum.inl
      (slotTuple.1.1.1, slotTuple.1.1.2.1, slotTuple.1.2)
  edge12 slotTuple :=
    Sum.inr (Sum.inl
      (slotTuple.1.1.1, slotTuple.1.1.2.2,
        D.endLabel slotTuple.1.1.1
          slotTuple.1.1.2.1 slotTuple.1.2))
  edge02 slotTuple :=
    Sum.inr (Sum.inr (I.cornerOf slotTuple.1.1, slotTuple.1.2))

/-- The signed triangle chain associated to tuple masses. A tuple
appears at an end only when it belongs to that occurrence. -/
def signedChain
    (D : FiniteNetworkBasicLP v wires n labels)
    (weights : Fin n → ℚ) :
    FiniteNetworkFlagTriangle D → ℚ :=
  fun slotTuple =>
    finiteNetworkFlagSign
      slotTuple.1.1.2.1 slotTuple.1.1.2.2 *
      weights slotTuple.1.2

end FiniteNetworkCornerIncidence

end SymPlGH.Core
