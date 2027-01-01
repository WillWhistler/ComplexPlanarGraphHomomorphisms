module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketStatefulProgram

/-!
# Exact stateful packet from a completed higher split

The source-built class sweep, physical membership scans, and exact
field-row normalization are composed at one completed marginal
split. The source, ray table, support frame, type cache, and query
prefix all retain their encoded runtime cost.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

end SymPlGH.Problem.CaiChen
