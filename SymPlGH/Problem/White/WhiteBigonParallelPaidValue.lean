module

public import SymPlGH.Problem.Native.NativeWhiteBigonPaidPassage
public import SymPlGH.Problem.White.WhiteBigonParallelMeasuredTrace
public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster

/-!
# The exact payment of the parallel white-bigon trace

The raw marked tables contribute their individual field
payments once. Only the host merge contributes the single
inverse colour count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH Source CopyPartition Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I ℂ

section Packet

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {U X : Type} [Fintype X] [DecidableEq X] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {a b : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  (packet : NativeMarkedSourcePacket sources a b u p X)
  (left : CheckerboardEncoderControl R false lc embed) (right : CheckerboardEncoderControl R true rc embed)

end Packet

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {U : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed}

end SymPlGH.TwoSorted
