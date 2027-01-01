module

public import SymPlGH.Core.OpeningTensoratorWordCoordinates
public import SymPlGH.Core.OuterTensorAssociatorCoordinates
public import SymPlGH.Core.OpeningTripleSupportPlacement

/-!
# Coherence of the supported physical triple tensorators

The matrix compositions are the two associations of the
linear tensorator. The inverse word is the successive
inverse passage, so associativity of the transported right
action gives equality in the original grouped coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical Kronecker TensorProduct

variable {H X : Type*} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]

local notation "B" => (H × X)
local notation "V₂" => (H × (X × X))
local notation "BL" => ((B × B) × B)
local notation "BR" => (B × (B × B))
local notation "VR" => (H × (X × (X × X)))
local notation "VL" => (H × ((X × X) × X))

end SymPlGH.CopyPartition
