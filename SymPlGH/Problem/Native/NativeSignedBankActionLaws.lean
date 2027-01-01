module

public import SymPlGH.Problem.Native.NativeSignedCurrentBankMate
public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket
public import SymPlGH.Problem.NativeSource.NativeSourceOneEmptyPacket
public import SymPlGH.Core.OldCarrierWordTransport

/-!
# Compose the finite bank action on old words

The right child crosses first. Turning the stored word
conjugates the inverse label action by the reflected bank
involution, as dictated by the two original current rails.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {v : Fin m → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)
  (F : NativePacketPassage A side colour) (G : NativePacketPassage B side colour)

local notation "Id[" T "]" => (1 : Matrix T T ℂ)
local notation "J[" a "]" => C.carriedAtomProbeChart
  (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected a)) D.root
local notation "Π[" a "]" => (J[a]*J[a]ᴴ)

end SymPlGH.TwoSorted.NativePacketPassage
