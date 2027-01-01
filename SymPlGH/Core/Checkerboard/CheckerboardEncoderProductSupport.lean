module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderComparison
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCopyProduct
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCounit
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import SymPlGH.Core.CarrierPassageTensorBlocks
/-!
# Support of the COPY product of uniform encoders

A recovery cap on one factor removes that factor. The
Gram support of the product therefore contains each old
support and also fixes the common uniform state.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {C X Y : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

local notation "η" => (Matrix.of (fun (_ : C) (_ : Unit) => (1 : ℂ)))
local notation "ε" => (checkerboardEncoderCounit : Matrix Unit C ℂ)

end SymPlGH.CopyPartition
