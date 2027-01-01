module

public import SymPlGH.Source.Fixed.FixedPairingCurveBoundaryParity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.DSimpPercent

/-!
# A complete curve component is a mod-two edge cycle

The indicator of all flags in one paired-port curve component is
constant across physical edges.  At each internal vertex, the occupied
ports are paired by the fixed local matching, so their sum vanishes in
`ZMod 2`.  The same holds at the distinguished outer vertex: its
occupied boundary flags come in an even number.  These are the exact
source-level hypotheses for a planar-map face-potential theorem.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open scoped Classical BigOperators

/-- The mod-two indicator on actual flags of a complete paired-port
curve component. -/
noncomputable def curveComponentIndicator
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start flag : Fin code.flag_count) : ZMod 2 :=
  if CurveConnected pairing start flag then 1 else 0

/-- Ports of one vertex lying in the complete curve component. -/
def CurveComponentVertexPorts
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start : Fin code.flag_count)
    (vertex : Fin code.vertexCount) :=
  {port : Fin (code.arity vertex) //
    CurveConnected pairing start (code.portFlag vertex port)}

/-- The ports of a curve component at a vertex are finite. -/
noncomputable instance instFintypeCurveComponentVertexPorts
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start : Fin code.flag_count)
    (vertex : Fin code.vertexCount) :
    Fintype (CurveComponentVertexPorts pairing start vertex) := by
  classical
  unfold CurveComponentVertexPorts
  infer_instance

end SymPlGH.Source
