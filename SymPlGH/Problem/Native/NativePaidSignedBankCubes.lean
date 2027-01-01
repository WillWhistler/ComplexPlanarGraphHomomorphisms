module

public import SymPlGH.Problem.Native.NativeSignedCurrentCubes

/-!
# Pay the two source squares on the marked collar cuts

The two paths of a square use the same original packet
passages and different orders of sewing. Each field table
is multiplied by the actual payment of the other path.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r x y : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {u : Fin x → Bool} {v : Fin y → Bool} {p : Fin x → R.PortCurrent} {q : Fin y → R.PortCurrent}
  {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}
  {f : Matrix Y X ℂ} (F : A.PaidMap B f)
  (probe : CheckerboardEncoderControl R side colour emb)
  (before : NativePacketPassage A side colour) (after : NativePacketPassage B side colour)

local notation "K" => P.field.K
local notation "Id" => (1 : Matrix I I ℂ)

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.SignedBankCurrentCrossing

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side other : Bool} {colour probeColour : I ↪ Fin l ⊕ Fin r}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb u p X}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)
  {W : NativePacketPassage A side colour} {a b : D.Label} (T : SignedBankCurrentCrossing D W a b)

local notation "Source" => PlacedCheckerboardSource R side other colour probeColour emb

end SymPlGH.TwoSorted.SignedBankCurrentCrossing

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {source : U → PlacedCheckerboardSource R false true lc rc emb} {a b : U}
  (W : NativeMarkedSourcePacket source a b u p X)
  (mirror : CheckerboardEncoderControl R false lc emb)

end SymPlGH.TwoSorted.NativeMarkedSourcePacket
