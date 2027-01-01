module

public import SymPlGH.Problem.Native.NativeCoringFineRead

/-!
# Read a native closed coupon from a larger occupied chart

The two charts are on the same signed physical word. The overlap
uses the charge-normalized projector already carried by the coupon's
input cut. Its transpose is the dense counter-reader row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
  (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed u p Y)

local notation "K" => P.field.K

end SymPlGH.TwoSorted.NativePacketCut
