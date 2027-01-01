module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayDegreeTwoInput
public import SymPlGH.Problem.CopyFanPathsBound
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree

/-!
# Read the retired M2 centre from the entered paid state

The original decoder handles and both path banks give the bounds
for the same COPY tree that the numbered cut writes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.BoundHostSlot

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

attribute [local irreducible] checkerboardDegreeTwoInputProgram degreeTwoStepRootCutsProgram

end SymPlGH.Record
