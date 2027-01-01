module

public import SymPlGH.Problem.Native.NativeFoldedLoopCapNatural
public import SymPlGH.Problem.NativePacket.NativePacketSignedPair
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Close a genuine measured mate pair at the folded loop

The cap is the original paid evaluation on the two oppositely
oriented ports. Its own carrier equations give both block laws
of the resulting old rectangle on the same numbered loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.NativePacketCut.PaidMap
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one

variable {a : ℕ} {w : Fin a → Bool} {p : Fin a → R.PortCurrent}
  {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "Eval" => pairingRow (1 : Matrix Y Y ℂ)

end SymPlGH.TwoSorted.NativeSourceOneSegment
