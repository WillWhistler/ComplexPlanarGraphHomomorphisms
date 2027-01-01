module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnOccupancy
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import SymPlGH.Problem.Native.NativeCodeKrausAtoms
public import SymPlGH.Core.Checkerboard.CheckerboardUniformAtom
public import SymPlGH.Core.SplitExpectationAtomChannel
public import SymPlGH.Core.SplitExpectationCodeAtoms
public import SymPlGH.Problem.Native.NativeSpatialSaturation

/-!
# The saturated current of a marked checkerboard return

The actual initial expectation supplies its atoms and its
uniform atom. The same spatial unitary places the saturated
return, occupies its original coefficients, and preserves
the common uniform atom.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "P₀" => C.split.codeAtom

end SymPlGH.TwoSorted.NativeUniformCodeModel
