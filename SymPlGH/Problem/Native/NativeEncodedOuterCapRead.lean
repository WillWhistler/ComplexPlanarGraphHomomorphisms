module

public import SymPlGH.Problem.Native.NativePaidOuterCap
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativeSource.NativeSourceOneClosedRead

/-!
# The fully occupied table of an encoded outer cap

Both input reads keep their own old packet and actual ambient
inclusion. The cap reads the original occupied product, with
the native chart lengths and both paid field factors.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneEncoding

open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one a b c d : U}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin n → Bool} {v : Fin m → Bool} {s : Fin n → R.PortCurrent} {t : Fin m → R.PortCurrent}
  {L : NativeMarkedSourcePacket source a b u s X} {Q : NativeMarkedSourcePacket source c d v t Y}
  (EL : NativeSourceOneEncoding one L) (ER : NativeSourceOneEncoding one Q)
  (cap : MarkedRectangularOperator R (Fin.append u v) (Fin.elim0 : Fin 0 → Bool) (Fin.append s t) 0)

local notation "paid" => (EL.read.tensor ER.read).finishWithOuterCap cap

end SymPlGH.TwoSorted.NativeSourceOneEncoding
