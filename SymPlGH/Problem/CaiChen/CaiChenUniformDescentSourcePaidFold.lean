module

public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentEntryProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
/-!
# Source-paid prefixes of homogeneous runtime descent lists

Each certified runtime entry names a higher split based on the
original CSP at one less than the current stack length. The costed
step preserves validity and the direct original-source record cap.
An indexed finite list therefore has the same stack bound at every
prefix, independently of the list's encoded length.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

end SymPlGH.Problem.CaiChen
