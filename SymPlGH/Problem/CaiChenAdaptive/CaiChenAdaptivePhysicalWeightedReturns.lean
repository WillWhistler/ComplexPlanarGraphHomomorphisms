module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedAlignment

/-!
# Weighted alignment through source-carrying return branches

The guarded query and terminal resolver decide which exact type row
is returned. Once that numeric row is proved exact for the current
prefix, physical return appends it to the active parent. These
theorems preserve weighted alignment under append-only ray discovery
without assuming that the partial cache contains every type.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

end SymPlGH.Problem.CaiChen
