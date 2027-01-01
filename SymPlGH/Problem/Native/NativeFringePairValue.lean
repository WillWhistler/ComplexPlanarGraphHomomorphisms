module

public import SymPlGH.Problem.Native.NativeBareCornerReplay
public import SymPlGH.Problem.Native.NativeFringeWholeReplay

/-!
# Read the genuine interchange cup in the host product

The original right decoder receives one end of the cup. Its
other end enters the bent left decoder at the same coordinate.
The two exterior old inputs keep their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker BigOperators

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y U : Type}
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket sources one one u p X} {B : NativeMarkedSourcePacket sources one one v q Y}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "H" => PlacedCheckerboardSource.matrix (sources one)
local notation "Id[" C "]" => (1 : Matrix C C ℂ)
local notation "J[" s "]" => hostRegularVector (checkerboardRegularHost H s)

end SymPlGH.TwoSorted.NativeFringePlacement
