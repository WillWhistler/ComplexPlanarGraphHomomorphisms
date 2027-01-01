module

public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.Native.NativeCurriedHostCornerSweep
/-!
# Original curried decoder at a degree-two strip cut

The saved strip produces the opposite square on the original
decoder with input order dual strip, decoder, strip. The old two
strip coordinates remain part of that input. Both shores use
their actual marked packet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition
open SymPlGH.TwoSorted.NativeFringePlacement
open scoped Matrix

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y U : Type}
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {root : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source root root u p X}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

private abbrev matrix := PlacedCheckerboardSource.matrix (source root)

local notation "H" => matrix (source := source) (root := root)

end SymPlGH.Record
