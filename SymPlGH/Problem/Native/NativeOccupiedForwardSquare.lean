module

public import SymPlGH.Problem.NativeSource.NativeSourceOneBankChart

/-!
# Reflect the forward equations of an original paid old map

The input and output retain their occupied charts and original
currents. The inverse passages are the actual marked adjoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH SymPlGH.CopyPartition SymPlGH.PhysicalPassage
open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

section Forward

variable {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (control : CheckerboardEncoderControl R side colour embed)
  {U V : MixedMatrixWord} (u : MarkedOwnerCut U) (v : MarkedOwnerCut V)
  {p : Fin u.length → R.PortCurrent} {q : Fin v.length → R.PortCurrent}
  {A : NativePacketCut R embed u.shores p X} {B : NativePacketCut R embed v.shores q Y}
  (first : NativePacketPassage A side colour) (last : NativePacketPassage B side colour)

local notation "Host" => chartOf (MarkedOwnerCut.site side) control.hostPacketCut
local notation "Id" => (1 : Matrix I I ℂ)

end Forward

variable {S : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n m : ℕ} {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  (W : OrderedWord u) (Z : OrderedWord v)
  (A : NativeMarkedSourcePacket source one one u p X)
  (B : NativeMarkedSourcePacket source one one v q Y)
  {g : Matrix Y X ℂ}

end SymPlGH.TwoSorted.NativeOccupiedCut
