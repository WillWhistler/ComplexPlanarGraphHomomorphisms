module

public import SymPlGH.Bridge.Challenge.ChallengePalettePlanarInsertion
public import SymPlGH.Diagram.ClosedBipartitePorts

/-!
# Finite edge names for a closed planar palette code

The side tags on a locally consistent labelled code give a finite
left/right port matching. This is the first structural step toward turning
a constructed closed gadget back into the statement's `RawCode` instance
format. The numbering is an executable increasing order on left-side
ports; the bit-time implementation proof of a reduction is not part of this file.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- Read the Boolean side tag of a labelled vertex. -/
def labelledVertexSide
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    Fin code.shape.vertexCount → Bool :=
  fun vertex => (code.signatureCode vertex).1

end SymPlGH.Bridge
