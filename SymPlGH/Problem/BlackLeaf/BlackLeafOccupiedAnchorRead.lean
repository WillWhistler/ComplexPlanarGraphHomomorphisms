module

public import SymPlGH.Problem.Native.NativeBlackLeafOccupiedTable
public import SymPlGH.Problem.Native.NativeRecordSumOnAnchors

/-!
# Read the exact coefficient at a black leaf's occupied anchors

The two named anchors are field columns of the original occupied
charts. Evaluating the marked rectangle on them retains their
normalizations and the rectangle's existing field payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped Classical Matrix BigOperators

variable {l r m n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}
  {X Y : Type}

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket sources one one u p X}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}
  (F : NativeFringePlacement A H)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Cut" => A.cut.dual
local notation "Empty" => NativePacketCut.empty R embed

end SymPlGH.TwoSorted.NativeFringePlacement

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket sources one one u p X}
  {V : NativeUniformCodeModel R true rc embed} (D : NativeBankShoreData V)
  (F : NativeFringePlacement A D.control)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Cut" => A.cut.dual
local notation "Empty" => NativePacketCut.empty R embed
local notation "Pass" => A.dual.right
local notation "Host" => physicalPinChart (physicalChannelNumbering rc)

end SymPlGH.TwoSorted.NativeBankShoreData
