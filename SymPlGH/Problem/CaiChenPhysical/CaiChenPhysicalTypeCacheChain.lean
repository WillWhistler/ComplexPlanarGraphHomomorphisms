module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheUpdate

/-!
# Termination and state cost of a chain of genuine type discoveries

Every cache-miss insertion adds exactly one physical type row. If the
initial aligned cache is empty and every transition is an in-range
source-paid insertion, the number of transitions is at most
`(n+1)d`. A faithful cache at every state also has the same encoded
marker-paid bit envelope. This is the potential and state-size part
of the recursive ComputeType proof; the TM2 recursive driver and its
call scheduling remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

private abbrev Row (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
private abbrev Rows (d : ℕ) :=
  listBitEncoding (Row d)
private abbrev Cache (d : ℕ) :=
  listBitEncoding (Rows d)

end SymPlGH.Problem.CaiChen
