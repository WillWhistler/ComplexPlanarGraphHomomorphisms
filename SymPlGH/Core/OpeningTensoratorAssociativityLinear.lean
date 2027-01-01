module

public import SymPlGH.Core.OpeningTensoratorWordLinear

/-!
# Associativity for the opening tensorator

On three simple opened vectors the two tensorators contract
successive inverse passages and then multiply the three base
factors. The identity reduces to associativity of the first
carrier's transported right action.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S K X Y Z : Type*} [CommRing S]
  [AddCommGroup K] [Module S K] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]

local notation "FX" => (K ⊗[S] X)
local notation "FY" => (K ⊗[S] Y)
local notation "FZ" => (K ⊗[S] Z)

end SymPlGH.CopyPartition
