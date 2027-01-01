module

public import SymPlGH.Source.Map.MapPhysicalEdgeRelation

/-!
# Canonical darts for physical edges

Each fixed-point-free pairing orbit contains exactly one dart whose
number is smaller than its mate's. This identifies the physical-edge
quotient with a subtype of the numbered darts. It applies to loops and
parallel edges because it selects occurrences, not endpoint pairs.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation

/-- The lower-numbered dart of a physical edge. -/
def CanonicalEdgeDart (code : MapCode) :=
  { dart : Fin code.dartCount // dart < code.pairing dart }

end SymPlGH.Source.MapCode
