module

public import SymPlGH.Core.OpenReferenceCoringActions
public import SymPlGH.Core.OpenReferenceCoring
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.TensorProductMatrixAssociator

/-!
# Ordered field tables for the two actions of the reference coring

The typed completion uses the same source and return crossings as
the field expression. Reading the inverse product square in the
ordered tensor bases gives the right-action naturality law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Kronecker TensorProduct

variable {S A B X Y : Type*} [Field S]
  [Ring A] [Algebra S A] [Ring B] [Algebra S B]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  {U V I J : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (bA : Basis U S A) (bB : Basis V S B) (bX : Basis I S X) (bY : Basis J S Y)

local notation "BA[" X "]" => bA.tensorProduct X
local notation "Id[" X "]" => (1 : Matrix X X S)

end SymPlGH.CopyPartition
