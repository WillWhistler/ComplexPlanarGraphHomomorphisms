module

public import SymPlGH.Problem.Native.NativeFringeBentReplay
public import SymPlGH.Problem.Native.NativeFringeInterchangeRead
public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup

/-!
# Feed the actual old cup into the signed replay

The original right decoder and the updated left decoder each
occur once. The two whole cup legs are attached at their allotted
ends, with the exterior signed cut unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.NativeOwner
open scoped Matrix Kronecker BigOperators

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y U : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {root : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source root root u p X} {B : NativeMarkedSourcePacket source root root v q Y}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "I[" D "]" => (1 : Matrix D D ℂ)

end SymPlGH.TwoSorted.NativeFringePlacement
