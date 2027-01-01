module

public import SymPlGH.Core.OpenReferenceCoringActions
public import SymPlGH.Core.OpenReferenceCoringActionCoordinates

/-!
# The reference coring rectangle in its original input order

The live input precedes the reference. Its return passage puts the
reference first, the Frobenius section doubles it, and the original
coupon is completed before closing the last slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Kronecker TensorProduct

section Linear

variable {S A X Y : Type*} [CommRing S] [Ring A] [Algebra S A]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

end Linear

section Coordinates

variable {S : Type*} [Field S]
  {U I J : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "Id[" T "]" => (1 : Matrix T T S)

variable {A X Y : Type*} [Ring A] [Algebra S A]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  (bA : Basis U S A) (bX : Basis I S X) (bY : Basis J S Y)

local notation "BA[" b "]" => bA.tensorProduct b

end Coordinates

end SymPlGH.CopyPartition
