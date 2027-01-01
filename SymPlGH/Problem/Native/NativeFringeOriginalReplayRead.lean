module

public import SymPlGH.Problem.NativeField.NativeFieldFringePlacement
public import SymPlGH.Problem.NativeSource.NativeSourceCrossingPaid
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment

/-!
# Pay the opposite decoder square on its original signed cut

Both sides sew the original field decoder and the original
opposite control. The port currents on the old word stay in
order and each rectangle retains its own field payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X U : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {root : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {packet : NativeMarkedSourcePacket source root root u p X}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "I₀" => (1 : Matrix I I ℂ)

end SymPlGH.TwoSorted.NativeFringePlacement
