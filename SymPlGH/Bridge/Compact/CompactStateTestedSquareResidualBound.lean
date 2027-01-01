module

public import SymPlGH.Bridge.Compact.CompactTracePhysicalSchurEntry
public import SymPlGH.Bridge.RowPivotSchurPhysicalSize

/-!
# Original-word bound for a compact state's physical residual entry

The state may be any intermediate compact basis, provided its
retained genuine samples occur as a sublist of one fixed tested list
and its designated pivots occur in the supplied coordinate list.
For a candidate/coordinate represented by residual positions in the
independent completed orders, the physical reduction entry equals a
Schur residual entry and has the uniform original-minor bit bound.

The remaining costed-fold obligation is to supply these embeddings
for every actual adaptive prefix and to cover selected coordinates
separately (their physical residual is zero). No costed builder or
prefix profile is inferred merely from this theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open scoped Matrix

end SymPlGH.Bridge
