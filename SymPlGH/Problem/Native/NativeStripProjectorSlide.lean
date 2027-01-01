module

public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.Native.NativeCurriedHostCornerSweep
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderMate
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# Move a leading projector through an occupied host strip

The two intermediate strip positions are summed against the same
native packet's column resolution. Both ends of the original strip
remain available on the ordered carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open SymPlGH.CopyPartition Matrix SymPlGH.Record
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X S : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  (packet : NativeMarkedSourcePacket sources one one word current X)

local notation "Γ" => packet.sourceOneArchiveRead.whole
local notation "H" => PlacedCheckerboardSource.matrix (sources one)
local notation "Projector" => nativeBareCorner H

private def operator (side : Bool) : Matrix (X × I) (I × X) ℂ :=
  if side then packet.right.operator else packet.left.operator

attribute [local irreducible] NativeMarkedSourcePacket.sourceOneArchiveRead
  NativeMarkedSourcePacket.operator

end SymPlGH.TwoSorted.NativeMarkedSourcePacket
