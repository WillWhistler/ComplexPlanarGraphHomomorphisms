module

public import SymPlGH.Problem.Native.NativeDetachedProjectedNorm
public import SymPlGH.Problem.Native.NativeOccupiedNormValue

/-!
# Read both norm queries in the original turned occupied chart

The detached state and every projected trial share the same old
output chart. The candidate's two input rails retain their original
host numbering and the exact field payment of the passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket sources one one u p X}

local notation "Empty" => NativePacketCut.empty R embed
local notation "Cut" => A.cut.dual

namespace NativeFringePlacement

variable {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}
  (F : NativeFringePlacement A H)

end NativeFringePlacement

namespace NativeBankShoreData

variable {V : NativeUniformCodeModel R true rc embed} (D : NativeBankShoreData V)
  (F : NativeFringePlacement A D.control)

local notation "Pass" => A.dual.right
local notation "Host" => physicalPinChart (physicalChannelNumbering rc)

end NativeBankShoreData

end SymPlGH.TwoSorted
