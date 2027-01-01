module

public import SymPlGH.Problem.Native.NativeDetachedProjectedNorm

/-!
# Field tables at the detached norm seams

The baseline sums the old decoder over the actual counit host.
The trial sums the two occupied host pins at the turned projector,
retaining the original signed word and the projector's field table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

local notation "Colour" => Fin l ⊕ Fin r
local notation "Empty" => NativePacketCut.empty R embed

namespace NativeFringePlacement

variable {U : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket source one one u p X}
  {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

end NativeFringePlacement

namespace NativeBankShoreData

variable {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativePacketCut R embed u p X}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  (W : NativePacketPassage A side colour) {ψ : X → ℂ}
  (state : (NativePacketCut.empty R embed).PaidMap A (Matrix.of fun x (_ : Unit) => ψ x))

local notation "Pins" => physicalChannelNumbering colour

end NativeBankShoreData
end SymPlGH.TwoSorted
