module

public import SymPlGH.Core.OpenedPassageUnitColumns
public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import SymPlGH.Core.SupportedOpeningTensorator
public import SymPlGH.Core.OpenedProductPlacement

/-!
# The normalized unit of an opened product

The base and carrier units give a unit of the unscaled
product. Passing each one through the inverse passage
reduces the two identities to the base and carrier unit
laws. The normalized product uses the reciprocal factor
on the unit column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

local notation "B" => (U × X)
local notation "I" => (1 : Matrix X X ℂ)

end SymPlGH.CopyPartition
