module

public import SymPlGH.Problem.Native.NativeDetachedClosedNorm
public import SymPlGH.Problem.NativePacket.NativePacketFilledResponse
public import SymPlGH.Problem.Marked.MarkedFilledCompletionCut

/-!
# The projected norm of the original detached root

Turn the trailing host port of the filled response. The marked
projector on the turned two-site input is the original current
projector read on reversed dual pins. Its reflected norm can be
compared with the root baseline in the coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Pins" => physicalChannelNumbering colour
local notation "Sw" => (Equiv.prodComm I I)
local notation "HostWord" => neutralChannelWord side

variable {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativePacketCut R embed u p X}
  (W : NativePacketPassage A side colour) {ψ : X → ℂ}
  (state : (NativePacketCut.empty R embed).PaidMap A (Matrix.of fun x (_ : Unit) => ψ x))

local notation "Reader" => filledReaderMap W.operator ψ

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition Matrix
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket source one one u p X}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

end SymPlGH.TwoSorted.NativeFringePlacement
