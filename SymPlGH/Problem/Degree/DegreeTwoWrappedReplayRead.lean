module

public import SymPlGH.Problem.Degree.DegreeTwoWrappedReplay
public import SymPlGH.Problem.Degree.DegreeTwoCyclicBareFaces

/-!
# Exact saved and live reads of the wrapped degree-two replay

The selected exterior is literal because an opening can split
an earlier owner. The new reference records the actual saved
word. Earlier owner rows and all other live rows retain their
own addresses and reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.TwoSorted

attribute [local irreducible] degreeTwoWrappedArcsProgram degreeTwoWrappedReplayProgram degreeTwoProjectedWriteProgram
  degreeTwoSavedArchiveAppendProgram degreeTwoCyclicSavedAndBoundProgram degreeTwoOpenedReplayProgram

end SymPlGH.Record
