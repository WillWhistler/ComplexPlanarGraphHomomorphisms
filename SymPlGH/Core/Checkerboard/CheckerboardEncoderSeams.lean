module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCopyProduct
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
/-!
# COPY seams of a complete checkerboard encoder

The two placements of an encoder on a COPY branch
have the same table after the own passage. The counit
removes the unchanged control branch.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical Matrix Kronecker

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]

local notation "Iₕ" => (1 : Matrix C C ℂ)
local notation "Δ" => (coordinateCopy : Matrix (C × C) C ℂ)

end SymPlGH.CopyPartition
