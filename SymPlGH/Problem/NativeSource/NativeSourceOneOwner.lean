module

public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster

/-!
# Read a source-one owner in the original port order

The enclosing currents retain the old ports. The left naturality
square compares the two actual read-and-passage rectangles over
the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {leftColour rightColour : I ↪ Fin l ⊕ Fin r} {U : Type}
  {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {a b one : U}

namespace NativeSourceOneEncoding

variable {O : NativeMarkedSourcePacket source a b u p X} (E : NativeSourceOneEncoding one O)
  (control : CheckerboardEncoderControl R false leftColour embed)

local notation "host" => control.hostPacketCut
local notation "wire" => NativePacketCut.PaidMap.identity host

end NativeSourceOneEncoding

variable [Nonempty I]
  {L : NativeUniformCodeModel R false leftColour embed} {N : NativeUniformCodeModel R true rightColour embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)

end SymPlGH.TwoSorted
