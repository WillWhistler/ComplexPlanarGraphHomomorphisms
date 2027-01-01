module

public import SymPlGH.Problem.Native.NativeGroupedFringeRows
public import SymPlGH.Problem.Native.NativeGroupedFringeClosure
public import SymPlGH.Problem.Native.NativeHostCornerMoves

/-!
# Read a black petal at the original retained colour

After the ordered host replay, its two decoders meet the original
corner projections. At a departing tip, the host decoder and the
earlier tip fringes close at the same original counit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition Matrix
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Left" => NativeFringeEntry sources one L
local notation "Right" => NativeFringeEntry sources one V
local notation "row" => checkerboardRowProjection (K := ℂ)
local notation "column" => checkerboardColumnProjection (PlacedCheckerboardSource.matrix (sources one))
local notation "q" => (Fintype.card I : ℂ)

end SymPlGH.TwoSorted.NativeFringeEntry
