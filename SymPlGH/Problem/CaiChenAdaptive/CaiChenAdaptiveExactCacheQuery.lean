module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheHit

/-!
# A registered adaptive query against an exact partial cache

The public adaptive prefix query first registers the weighted ray of
one supported full extension, then looks up the assigned name in a
physical cache level. If that level stores only already completed
types, a hit is exact after registry extension. No level needs to
contain all types.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private abbrev F (d : ℕ) := finBitEncoding d

end SymPlGH.Problem.CaiChen
