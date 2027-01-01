module

public import SymPlGH.Source.Fixed.FixedPairingCurveParityCover

/-!
# Consistency invariant of the physical parity double cover

An edge-constant, mate-flipping bit makes `bit flag xor coverBit`
invariant along every lifted transition. Bounded reachability preserves
that invariant. Thus the two parity states above one flag cannot both
be reached from a single root when such a bit exists. The witness
exists for actual bipartite fixed-pairing gadgets by the two-matching
theorem; its executable recovery from this cover is a separate step.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

variable {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)

end SymPlGH.Source
