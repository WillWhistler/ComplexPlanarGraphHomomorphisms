module

public import SymPlGH.Core.OpeningTensoratorAssociativityLinear
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.SupportedOpeningTensoratorCoordinates

/-!
# Coordinates of the inverse word and its tensorator

The inverse word matrix is the product of its two adjacent
placements. Grouping or ungrouping the carrier factors only
reindexes rows and columns of the tensorator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical Kronecker TensorProduct

variable {K X Y : Type*} [AddCommGroup K] [Module ℂ K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
variable {U I J : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
variable (bK : Basis U ℂ K) (bX : Basis I ℂ X) (bY : Basis J ℂ Y)

local notation "KX" => Module.Basis.tensorProduct bK bX
local notation "XK" => Module.Basis.tensorProduct bX bK
local notation "KY" => Module.Basis.tensorProduct bK bY
local notation "YK" => Module.Basis.tensorProduct bY bK
local notation "XY" => Module.Basis.tensorProduct bX bY

end SymPlGH.CopyPartition
