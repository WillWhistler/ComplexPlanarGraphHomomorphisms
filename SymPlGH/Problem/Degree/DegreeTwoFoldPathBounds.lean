module

public import SymPlGH.Problem.CopyFanPathsBound
public import SymPlGH.Problem.Degree.DegreeTwoOpenedFanFold
public import SymPlGH.Problem.Degree.DegreeTwoOpenedFanFoldRead

/-!
# Keep every decoder and corner path within the counted M2 fold

Each visit starts with the registry returned by the last one.
The two refreshed directories remain aligned all the way to
the word compiler that reads the saved middle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Complexity.TM2ThreadedListFold

attribute [local irreducible] copyFanOuterStepProgram copyFanStepReadProgram physicalCopyFanClockReplayProgram

end SymPlGH.Record
