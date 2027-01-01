module

public import SymPlGH.Problem.Native.NativePlacedCoringRectangle
public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import SymPlGH.Problem.Marked.MarkedOperatorState

/-!
# Read an ordered paid rectangle at its original two inputs

Both input gauges come from the fixed physical charts. The common
cut is sewn by its isometric chart and the surviving coefficient
is the rectangle's exact field payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r a x y : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {U I J : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {u : Fin a → Bool} {i : Fin x → Bool} {j : Fin y → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin x → R.PortCurrent} {t : Fin y → R.PortCurrent}
  {A : NativePacketCut R emb u p U} {X : NativePacketCut R emb i q I} {Y : NativePacketCut R emb j t J}

local notation "Colour" => (Fin l ⊕ Fin r)

namespace NativePacketCut.PaidMap

end NativePacketCut.PaidMap

end SymPlGH.TwoSorted
