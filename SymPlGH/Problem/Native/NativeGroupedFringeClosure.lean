module

public import SymPlGH.Problem.Native.NativeFringeShoreUnit
public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart
public import SymPlGH.Problem.NativePacket.NativePacketMate
public import SymPlGH.Problem.NativeSource.NativeSourceOneFixedCoupons
public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
/-!
# Close the grouped decoder at its original shore

The native counit leaves the signed input word as the sole
remaining interval. Its genuine bend is transparent for the
opposite physical passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition
open scoped Matrix Kronecker BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X U : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativeMarkedSourcePacket source one one u p X}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

local notation "uniform" => (Matrix.of (fun (_ : I) (_ : Unit) => (1 : ℂ)))

/-- The closed column of a placement. -/
def closedColumn (F : NativeFringePlacement A H) : Matrix X Unit ℂ :=
  Matrix.of fun x (_ : Unit) => (uniformᴴ * F.decoder) () x

/-- The actual retired root closes on the original host and
bends its entire old signed index once. -/
def closedState (F : NativeFringePlacement A H) :
    (NativePacketCut.empty R embed).PaidMap A.cut.dual F.closedColumn := by
  let state := (F.paid.series H.paidCounit).bend.removeEmptyOutputLeft
  exact state

variable [Nonempty I] {L : NativeUniformCodeModel R false lc embed} {V : NativeUniformCodeModel R true rc embed}

end SymPlGH.TwoSorted.NativeFringePlacement
