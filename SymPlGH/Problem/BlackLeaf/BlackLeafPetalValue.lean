module

public import SymPlGH.Problem.Native.NativeHostCornerMoves

/-!
# Closing the detached roots of a black petal

After the fringe interchange the trace factors into the two
decoder values and an inverse colour count. Each root that
loses all incidences closes with its physical counit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition
open scoped Matrix

variable {C K : Type*} [Fintype C] [DecidableEq C] [Field K] [StarRing K]
  {H : Matrix C C K} (hadamard : H.IsHadamard) (live : (Fintype.card C : K) ≠ 0)

local notation "P" => checkerboardRowProjection (K := K)
local notation "Q" => checkerboardColumnProjection H
local notation "k" => ((Fintype.card C : K)⁻¹)

include hadamard live

end SymPlGH.TwoSorted
