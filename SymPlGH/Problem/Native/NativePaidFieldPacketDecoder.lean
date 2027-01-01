module

public import SymPlGH.Core.FieldDecoderOpposite
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Placed.PlacedFieldDecoderGather
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# The paid decoder on its two original occupied cuts

Gather the two actual charged projectors at their common output.
The resulting neutral output reads the product of the two class
inclusions with both original field payments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l q : ℕ} {P : Presentation l q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {X Y : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : Fin 1 → R.PortCurrent}
  (A : NativePacketCut R embed rightControl p X)
  (B : NativePacketCut R embed rightControl (-p) Y)
  (C : NativePacketCut R embed rightControl 0 (Fin q))
  (J : Matrix (Fin q) X ℂ) (K : Matrix (Fin q) Y ℂ)

local notation "pin" => controlEmbedding l q
local notation "H" => physicalPinChart pin
local notation "pins" => returnAppendPins pin pin
local notation "μ" => (coordinateCopy (C := Fin q))ᴴ

end SymPlGH.TwoSorted.FieldReaderCycle
