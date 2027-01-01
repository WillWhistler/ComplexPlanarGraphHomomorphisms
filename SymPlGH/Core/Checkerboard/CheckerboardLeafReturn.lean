module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCopyProduct
public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderComparison
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
/-!
# The diagonal read of a checkerboard leaf

The old state lies between two copies of the input
colour. One control passes it and is multiplied by
the other. The surviving control has its old colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical Matrix Kronecker

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

local notation "Δ" => (coordinateCopy : Matrix (C × C) C ℂ)

end SymPlGH.CopyPartition
