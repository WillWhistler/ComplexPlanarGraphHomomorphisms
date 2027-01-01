module

public import SymPlGH.Complexity.Structured.RationalMatrixPivotTranscriptStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# Physical rational Gaussian pivot-column transcript

The transcript step folds over a supplied column schedule. Its matrix
projection is the Gaussian fold, and its printed pivot list is
an ordered sublist of the columns actually consumed. These facts are
independent of matrix shape and pivot-minor semantics.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding
private abbrev NL := listBitEncoding N

end SymPlGH.Bridge
