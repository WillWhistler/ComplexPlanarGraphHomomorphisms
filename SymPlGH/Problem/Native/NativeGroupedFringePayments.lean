module

public import SymPlGH.Problem.Native.NativeGroupedFringeRows
public import SymPlGH.Problem.Native.NativeBlackLeafDecoderColumnRead

/-!
# The paid columns of a grouped fringe

The ordered coordinate product uses the same original host colour
for its two children. The physical COPY contributes the fixed
wire square; the input gauges are precisely the original product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

local notation "Entry" => NativeFringeEntry sources one H

variable [Nonempty I] (L : CheckerboardEncoderControl R false lc embed)
  (V : CheckerboardEncoderControl R true rc embed)

end SymPlGH.TwoSorted.NativeFringeEntry
