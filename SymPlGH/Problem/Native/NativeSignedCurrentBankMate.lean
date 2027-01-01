module

public import SymPlGH.Problem.Native.NativeBankAdjointLabels
public import SymPlGH.Problem.NativePacket.NativePacketMate

/-!
# Label action of the stored mate of a signed word

Turning a stored word interchanges its two carrier positions
and reflects the two current rails. The mate therefore acts
on reflected bank labels in the opposite direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {w : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb w p X} (W : NativePacketPassage A side colour)
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)

local notation "Host" => (I × I)
local notation "Id" => (1 : Matrix X X ℂ)
local notation "J[" i "]" => C.carriedAtomProbeChart
  (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected i)) D.root

private def turn : Host × X ≃ X × Host :=
  (Equiv.prodCongr (Equiv.prodComm I I) (Equiv.refl X)).trans (Equiv.prodComm Host X)

namespace NativePacketPassage

end NativePacketPassage

namespace SignedBankCurrentCrossing

variable [Nonempty I]

end SignedBankCurrentCrossing
end SymPlGH.TwoSorted
