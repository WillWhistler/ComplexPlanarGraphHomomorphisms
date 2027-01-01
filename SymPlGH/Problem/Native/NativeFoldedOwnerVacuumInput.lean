module

public import SymPlGH.Problem.BankVacuumAtOppositeGate
public import SymPlGH.Problem.Entrance.EntranceVacuumPayments

/-!
# Keep only the folded shore's vacuum input in an original owner

The opposite selected vacuum is fed at its actual slot in the
paid right-then-left rectangle. Its transparency leaves the
assigned-shore naturality on the same old output cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

section Opposite

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side opposite : Bool}
  {colour otherColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  (probe : CheckerboardEncoderControl R opposite otherColour embed)
  {source : PlacedCheckerboardSource R side opposite colour otherColour embed}
  {label : D.Label}

end Opposite

section LeftFold

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U Y : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {L : NativeUniformCodeModel R false lc embed}
  {V : NativeUniformCodeModel R true rc embed} (left : NativeBankShoreData L) (right : NativeBankShoreData V)
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {cut : NativePacketCut R embed u p Y}
  {ell : left.Label} {rho : right.Label}

local notation "LeftAtom" => Fin L.split.blockCount
local notation "RightAtom" => Fin V.split.blockCount
local notation "Id" => (1 : Matrix LeftAtom LeftAtom ℂ)
local notation "LeftCut" => left.labelPacketCut ell
local notation "RightCut" => right.labelPacketCut rho

end LeftFold
end SymPlGH.TwoSorted.NativeBankShoreData
