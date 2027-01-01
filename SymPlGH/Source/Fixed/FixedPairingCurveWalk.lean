module

public import SymPlGH.Source.Fixed.FixedPairingCurveLocal

/-!
# Marked walks on actual fixed-pairing shape tables

An elementary curve move is either one coded edge or one pass through
a matched pair of ordered ports. A reference curve marks the slots it
occupies, once per paired slot. At a through-move, the crossing bit is
the parity of the marked slots whose chords interleave the move's chord.

The remaining topological obligation is to construct a side bit on
flags with this local crossing rule from componentwise outer-planarity.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve

/-- A physically labelled elementary move in a fixed-pairing shape. -/
inductive CurveMove {code : ShapeCode}
    (pairing : FixedPortPairing code) :
    Fin code.flag_count → Fin code.flag_count → Type
  | edge (flag : Fin code.flag_count) :
      CurveMove pairing flag (code.pairing flag)
  | through (vertex : Fin code.vertexCount)
      (port : Fin (code.arity vertex)) :
      CurveMove pairing (code.portFlag vertex port)
        (code.portFlag vertex (pairing.mate vertex port))

/-- Every elementary curve move can be traversed in reverse. -/
def CurveMove.reverse {code : ShapeCode}
    (hwell : code.WellFormed)
    {pairing : FixedPortPairing code}
    {first last : Fin code.flag_count}
    (move : CurveMove pairing first last) :
    CurveMove pairing last first := by
  cases move with
  | edge =>
      simpa only [hwell.pairing_involutive first] using
        (CurveMove.edge (pairing := pairing) (code.pairing first))
  | through vertex port =>
      simpa [pairing.mate_involutive] using
        (CurveMove.through (pairing := pairing) vertex
          (pairing.mate vertex port))

/-- Designated passes of one reference curve through vertex slots.
Disjointness prevents both orientations of one local pass from being
counted twice. -/
structure ReferencePasses {code : ShapeCode}
    (pairing : FixedPortPairing code) where
  slots : (vertex : Fin code.vertexCount) →
    Finset (Fin (code.arity vertex))
  mate_not_mem :
    ∀ vertex port, port ∈ slots vertex →
      pairing.mate vertex port ∉ slots vertex

/-- Parity of reference passes crossing one local chord. The code's
ordered-port table supplies the clockwise cyclic order. -/
def ReferencePasses.localCrossingParity
    {code : ShapeCode} {pairing : FixedPortPairing code}
    (reference : ReferencePasses pairing)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) : Bool :=
  decide (((reference.slots vertex).filter
    (fun other => pairing.CrossesAt vertex port other)).card % 2 = 1)

/-- A side assignment for one reference marking, phrased entirely in
the shape's actual flag and port tables. This is the finite separation
certificate a planar map must provide. -/
structure ReferenceSideData {code : ShapeCode}
    {pairing : FixedPortPairing code}
    (reference : ReferencePasses pairing) where
  side : Fin code.flag_count → Bool
  edge_preserves :
    ∀ flag, side (code.pairing flag) = side flag
  through_crossing :
    ∀ vertex port,
      reference.localCrossingParity vertex port =
        (side (code.portFlag vertex port) ^^
          side (code.portFlag vertex
            (pairing.mate vertex port)))

end SymPlGH.Source
