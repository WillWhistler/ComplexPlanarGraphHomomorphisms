module

public import SymPlGH.Source.Fixed.FixedPairingCurveSideCorrection
public import SymPlGH.Source.Permutation.PermutationWalk
/-!
# Closed-reference side normalization at the actual outer boundary

For a complete closed reference component, the canonical face
potential is constant around the distinguished outer vertex. A
correction supported on the selected component vanishes at every
boundary flag, so the constructed Boolean side table is constant
there. This establishes the exact `HasClosedBoundarySide` resource
used by the shape-level arc-versus-closed parity theorem.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve
open scoped Classical

variable {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count)

/-- The alternating correction is supported on the selected complete
curve component. -/
def CompleteCurveAlternatingCorrection.Supported
    (correction :
      CompleteCurveAlternatingCorrection pairing start) : Prop :=
  ∀ flag,
    ¬ CurveConnected pairing start flag →
      correction.bit flag = 0

end SymPlGH.Source
