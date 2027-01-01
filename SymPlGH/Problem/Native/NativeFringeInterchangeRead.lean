module

public import SymPlGH.Problem.Native.NativeFringeOriginalReplayRead

/-!
# The open interchange on two original signed decoder cuts

Keep both incoming words and both actual field decoders. The
right word's passage exchanges their one-site outputs before
the right decoder reads its original word again.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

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
