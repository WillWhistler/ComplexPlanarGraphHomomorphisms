module

public import SymPlGH.Problem.ClosedStateSeamTest
public import SymPlGH.Problem.Native.NativeFringeNormSeamTable

/-!
# Read the original decoder before closing its host

The occupied chart and the physical host pin give the field
entry of the same paid decoder. Turning the input chart for
the closed state uses the reciprocal gauge at the same payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket source one one u p X}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

local notation "Colour" => Fin l ⊕ Fin r
local notation "Empty" => NativePacketCut.empty R embed

end SymPlGH.TwoSorted.NativeFringePlacement
