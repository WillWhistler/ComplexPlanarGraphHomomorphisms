module

public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Core.TensorProductMatrixAssociator

/-!
# Reading the supported product in tensor coordinates

A matrix of a product gives a bilinear multiplication in a
chosen basis. Its matrix association and unit equations read
as ordinary association and the supported unit law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical Kronecker TensorProduct

variable {K U : Type*} [AddCommGroup K] [Module ℂ K] [Fintype U] [DecidableEq U]
variable (basis : Basis U ℂ K)

local notation "KK" => Module.Basis.tensorProduct basis basis
local notation "I" => (1 : Matrix U U ℂ)

end SymPlGH.CopyPartition
