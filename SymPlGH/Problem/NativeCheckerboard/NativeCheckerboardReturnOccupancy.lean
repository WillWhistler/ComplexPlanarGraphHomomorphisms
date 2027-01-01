module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentConstruction
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates
public import SymPlGH.Problem.Native.NativeCodeKrausAtoms
public import SymPlGH.Problem.NativeField.NativeFieldExpectation

/-!
# The whole return in the native common code

Finite rays on the literal host word give an initial expectation.
Its Kraus atoms belong to the common code, so their transported
columns provide coordinates for the whole return on that carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition ChannelProjection Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype G]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

end SymPlGH.TwoSorted.NativeUniformCodeModel
