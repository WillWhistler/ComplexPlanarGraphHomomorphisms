module

public import SymPlGH.Problem.Native.NativeOccupiedStructuralRead
public import SymPlGH.Problem.Native.NativeOccupiedTwoBankNaturality
public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket

/-!
# Group the genuine charged cut across a word concatenation

The tensor read on the two old packets has the same occupied
projector as the native concatenated packet. Both passage
squares transport through this identification.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH SymPlGH.CopyPartition SymPlGH.PhysicalPassage
open CategoryTheory CategoryTheory.Idempotents MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {U V : MixedMatrixWord} (u : MarkedOwnerCut U) (v : MarkedOwnerCut V)
  {p : Fin u.length → R.PortCurrent} {q : Fin v.length → R.PortCurrent}
  (A : NativePacketCut R embed u.shores p X) (B : NativePacketCut R embed v.shores q Y)

local notation "Left" => chartOf u A
local notation "Right" => chartOf v B
local notation "Joined" => chartOf (MarkedOwnerCut.pair u v) (NativePacketCut.tensor A B)
local notation "TensorChart" => Chart.tensor (Sigma.snd (chartOf u A)) (Sigma.snd (chartOf v B))

variable {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (control : CheckerboardEncoderControl R side colour embed)
  (first : NativePacketPassage A side colour) (second : NativePacketPassage B side colour)

local notation "Host" => chartOf (MarkedOwnerCut.site side) (CheckerboardEncoderControl.hostPacketCut control)

variable {I₀ S : Type} [Fintype I₀] [DecidableEq I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (F : NativeMarkedSourcePacket source one one u.shores p X) (G : NativeMarkedSourcePacket source one one v.shores q Y)

end SymPlGH.TwoSorted.NativeOccupiedCut
