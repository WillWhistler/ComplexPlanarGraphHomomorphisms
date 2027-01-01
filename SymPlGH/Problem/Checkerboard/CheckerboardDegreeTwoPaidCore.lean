module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayDegreeTwo

/-!
# Numbered host writes of the priced degree-two move
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted

attribute [local irreducible] degreeTwoPaidWrappedReplayProgram
  degreeTwoOpenedReplayProgram degreeTwoProjectedWriteProgram
  degreeTwoCyclicSavedAndBoundProgram degreeTwoSavedArchiveAppendProgram

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k

attribute [local irreducible] checkerboardDegreeTwoReplayProgram checkerboardDegreeTwoInputProgram
  degreeTwoPricedRootReplayProgram degreeTwoPaidRootReplayProgram

end SymPlGH.Record
