module

public import SymPlGH.Core.SupportedOpeningTensorator
public import SymPlGH.Core.SupportedTensoratorIsometry
public import SymPlGH.Core.OpenedCarrierMap

/-!
# Naturality at the last carrier of the opening

The last carrier is an identity factor of the tensorator.
Applying a map there commutes with the tensorator, including
when both copies of the base are projected to their support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {U X Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

local notation "IU" => (1 : Matrix U U ℂ)
local notation "IX" => (1 : Matrix X X ℂ)
local notation "IB" => (1 : Matrix (U × X) (U × X) ℂ)

end SymPlGH.CopyPartition
