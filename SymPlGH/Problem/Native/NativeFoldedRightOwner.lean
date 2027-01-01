module

public import SymPlGH.Problem.Native.NativeFoldedOwnerVacuumInput
public import SymPlGH.Problem.NativePacket.NativePacketSuffixUnit

/-!
# Keep the right current input of an original folded owner

The opposite vacuum occupies the second slot of the original
right-then-left rectangle. The right cut is the same occupied
word in its original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I Y : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {L : NativeUniformCodeModel R false lc embed}
  {V : NativeUniformCodeModel R true rc embed} (left : NativeBankShoreData L) (right : NativeBankShoreData V)
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {cut : NativePacketCut R embed u p Y}
  {ell : left.Label} {rho : right.Label}

local notation "LeftAtom" => Fin L.split.blockCount
local notation "RightAtom" => Fin V.split.blockCount
local notation "Id" => (1 : Matrix RightAtom RightAtom ℂ)
local notation "LeftCut" => left.labelPacketCut ell
local notation "RightCut" => right.labelPacketCut rho

end SymPlGH.TwoSorted.NativeBankShoreData
