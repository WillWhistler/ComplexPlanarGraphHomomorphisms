module

public import SymPlGH.Source.Fixed.FixedPairingCurveComponents
public import SymPlGH.Source.CanonicalRotation
public import SymPlGH.Source.FinitePairing

/-!
# Boundary parity of a paired-port curve component

Every curve component has an even number of boundary ends. Edge pairing
pairs all of its flags, while local port pairing pairs its internal ends;
the remaining boundary flags therefore occur evenly. This does not
show that a connected component has at most two boundary ends.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open scoped Classical

/-- The flags reachable along one paired-port curve. -/
def CurveComponentFlags {code : ShapeCode}
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) :=
  {flag : Fin code.flag_count // CurveConnected pairing start flag}

/-- The internal ordered ports lying on one paired-port curve. -/
def CurveComponentPorts {code : ShapeCode}
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) :=
  {slot : Σ vertex : Fin code.vertexCount,
      Fin (code.arity vertex) //
    CurveConnected pairing start
      (code.portFlag slot.1 slot.2)}

/-- The boundary ends lying on one paired-port curve. -/
def CurveComponentBoundary {code : ShapeCode}
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) :=
  {boundary : Fin code.boundaryCount //
    CurveConnected pairing start (code.boundaryFlag boundary)}

/-- The flags of a curve component are finite. -/
noncomputable instance instFintypeCurveComponentFlags
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) :
    Fintype (CurveComponentFlags pairing start) := by
  classical
  unfold CurveComponentFlags
  infer_instance

/-- The ports of a curve component are finite. -/
noncomputable instance instFintypeCurveComponentPorts
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) :
    Fintype (CurveComponentPorts pairing start) := by
  classical
  unfold CurveComponentPorts
  infer_instance

/-- The boundary ports of a curve component are finite. -/
noncomputable instance instFintypeCurveComponentBoundary
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) :
    Fintype (CurveComponentBoundary pairing start) := by
  classical
  unfold CurveComponentBoundary
  infer_instance

end SymPlGH.Source
