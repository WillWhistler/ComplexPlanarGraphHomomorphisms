module

public import SymPlGH.Core.OpeningTensoratorWordLinear
public import SymPlGH.Core.SupportedOpeningTensorator
public import SymPlGH.Core.Physical.PhysicalRegularFrobenius
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.TensorProductMatrixAssociator

/-!
# Coordinate forms of the opening action and its product law

The right action is the regrouped inverse passage followed by
multiplication. Naturality of the adjoint multiplication in
coordinates gives the inverse product law on tensors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical Kronecker TensorProduct

variable {K X : Type*} [AddCommGroup K] [Module ℂ K] [AddCommGroup X] [Module ℂ X]
variable {U Y : Type*} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
variable (bK : Basis U ℂ K) (bX : Basis Y ℂ X)

local notation "KK" => Module.Basis.tensorProduct bK bK
local notation "KX" => Module.Basis.tensorProduct bK bX
local notation "XK" => Module.Basis.tensorProduct bX bK
local notation "I" => (1 : Matrix U U ℂ)
local notation "J" => (1 : Matrix Y Y ℂ)

end SymPlGH.CopyPartition
