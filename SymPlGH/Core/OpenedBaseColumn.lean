module

public import SymPlGH.Core.OpenedRelativeProductUnit
public import SymPlGH.Core.Matrix.MatrixColumnTensorActions
public import SymPlGH.Core.FrobeniusRegularPointRepresentation

/-!
# The normalized inclusion of the base columns

The carrier unit gives the base inclusion. The reciprocal
square-root scale cancels the scale of multiplication, so
the induced left base action is ordinary multiplication
on the base coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {U X : Type*} [Fintype U] [Fintype X] [DecidableEq X]

local notation "B" => (U × X)
local notation "IX" => (1 : Matrix X X ℂ)

variable (q : ℕ) (P : Matrix U U ℂ) (η : Matrix X Unit ℂ)

local notation "Q" => openedCarrierSupport P X

omit [DecidableEq X] in
/-- Tensoring a scalar multiple of a column on the left. -/
theorem columnTensor_smul_left {I J : Type*} (s : ℂ) (a : Matrix I Unit ℂ) (b : Matrix J Unit ℂ) :
    columnTensor (s • a) b = s • columnTensor a b :=
  (columnTensorRightLinear b).map_smul s a

omit [DecidableEq X] in
/-- Tensoring a scalar multiple of a column on the right. -/
theorem columnTensor_smul_right {I J : Type*} (s : ℂ) (a : Matrix I Unit ℂ) (b : Matrix J Unit ℂ) :
    columnTensor a (s • b) = s • columnTensor a b :=
  (columnTensorLeftLinear a).map_smul s b

variable [DecidableEq U]

end SymPlGH.CopyPartition
