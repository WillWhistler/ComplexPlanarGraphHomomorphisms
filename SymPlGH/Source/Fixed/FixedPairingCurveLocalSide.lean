module

public import SymPlGH.Source.Fixed.FixedPairingCurveWalk

/-!
# A local side primitive for fixed-pairing curves

At each vertex, a marked chord separates the port positions strictly
between its two ends from the remaining port positions.  The parity of
the marked chords containing a port is a local side bit.  Traversing a
paired chord changes this bit exactly when that chord interleaves an odd
number of marked chords.  This supplies the vertex-local part of the
side certificate; matching these local primitives across actual edges
is the remaining global planar-separation problem.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- A port lies strictly inside a chord in the linearized cyclic order. -/
def FixedPortPairing.StrictInside
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (chord port : Fin (code.arity vertex)) : Prop :=
  min chord.val (pairing.mate vertex chord).val < port.val ∧
    port.val < max chord.val (pairing.mate vertex chord).val

/-- Whether a port lies strictly inside a chord at a vertex is decidable. -/
instance FixedPortPairing.instDecidableStrictInside
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (chord port : Fin (code.arity vertex)) :
    Decidable (pairing.StrictInside vertex chord port) := by
  unfold FixedPortPairing.StrictInside
  infer_instance

end SymPlGH.Source
