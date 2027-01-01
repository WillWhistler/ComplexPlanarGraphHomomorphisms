module

public import SymPlGH.Problem.Native.NativeSaturatedReader
public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# The cable read on a numbered atom and matrix host

The normalization of the probe chart cancels between the
inclusion at the input atom and the output probe chart. Thus
the literal cable is read with the original, unscaled atoms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private def pairVector {X Y : Type} (v : X → ℂ) (w : Y → ℂ) : X×Y → ℂ :=
  fun p => v p.1 * w p.2

end SymPlGH.TwoSorted
