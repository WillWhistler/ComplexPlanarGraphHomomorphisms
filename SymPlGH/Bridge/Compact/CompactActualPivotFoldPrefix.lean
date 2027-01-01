module

public import SymPlGH.Bridge.Compact.CompactActualRowPrefix
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Bridge.FieldPivotRowFoldScalarEnvelope
/-!
# Actual compact-generated physical fold prefix realization

The adaptive positive-word trace has an earlier compact state at
every prefix of its accepted rows. Stable first-occurrence numeric
pivot serialization maps that prefix to the exact physical row-list
prefix consumed by the fixed-field standard TM2 fold. This proves
the compact-specific prefix-realization premise without assuming a
row-order or pivot uniqueness beyond the compact builder's
invariants. Duplicate coordinate values are allowed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)
  {I A : Type} [DecidableEq I] [DecidableEq P.K]
  [DecidableEq A]

end SymPlGH.Bridge
