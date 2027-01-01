module

public import SymPlGH.Source.Fixed.FixedPairingChordSwitch
public import SymPlGH.Source.Fixed.FixedPairingCurveConnectedEnds
public import SymPlGH.Source.TwoMatchingClosedOrbit
public import SymPlGH.Source.FinitePairing
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.ZMod.Basic
/-!
# The closed curve remains connected around the switched pass

The deleted local through-pair on a closed curve has a detour
through the original physical edges and retained through-pairs.
When the other selected chord belongs to a different curve,
this detour survives the switch at their common vertex.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram SymPlGH.Source.MarkedCurve
open scoped Classical

variable {code : ShapeCode} (well : code.WellFormed)
  (pairing : FixedPortPairing code) (v : Fin code.vertexCount)
  {a b c d : Fin (code.arity v)}
  (ab : pairing.mate v a = b) (cd : pairing.mate v c = d)
  (hab : a < b) (hbc : b < c) (hcd : c < d)

local notation "fresh" => pairing.switchChords v ab cd hab hbc hcd
local notation "flag" => code.portFlag v
local notation "oldMate" => pairing.mateFlag well

end SymPlGH.Source
