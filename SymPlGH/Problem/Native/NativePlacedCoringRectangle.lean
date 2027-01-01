module

public import SymPlGH.Core.ClosedReferenceCoringCoordinates
public import SymPlGH.Problem.Native.NativeTypedReferencePath
public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation

/-!
# Sew the original paid coring rectangle

The spectator on the outside retains its original chart. The two
returns and the original coupon occur once in the indicated
composition, and the rebracketing changes only the cut grouping.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r a x y : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {U I J : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {u : Fin a → Bool} {i : Fin x → Bool} {j : Fin y → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin x → R.PortCurrent} {t : Fin y → R.PortCurrent}
  (A : NativePacketCut R emb u p U) (X : NativePacketCut R emb i q I) (Y : NativePacketCut R emb j t J)

variable {m : Matrix U (U × U) ℂ} {s : Matrix (U × U) U ℂ}
  {back : Matrix (U × I) (I × U) ℂ} {forward : Matrix (I × U) (U × I) ℂ}
  {afterBack : Matrix (U × J) (J × U) ℂ} {f : Matrix J I ℂ} {h : Matrix U J ℂ}

local notation "Id[" V "]" => (1 : Matrix V V ℂ)

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
