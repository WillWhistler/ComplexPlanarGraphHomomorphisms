module

public import SymPlGH.Core.Physical.PhysicalRegularTensoratorBalance
public import SymPlGH.Core.SupportedTensoratorIsometry
public import SymPlGH.Core.SupportedOpeningTensorator
public import SymPlGH.Core.PartialIsometryOnSupportedComplement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!
# The unitary physical tensorator on the balanced range

The source is the orthogonal complement of the balancing
differences inside the supported product of opened carriers.
The target is the regular support on the composite carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical Kronecker TensorProduct InnerProductSpace

variable {C Y Z : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "bH" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun H ℂ)
local notation "bY" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun Y ℂ)
local notation "bZ" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun Z ℂ)
local notation "KK" => Module.Basis.tensorProduct bH bH
local notation "KY" => Module.Basis.tensorProduct bH bY
local notation "KZ" => Module.Basis.tensorProduct bH bZ
local notation "YZ" => Module.Basis.tensorProduct bY bZ
local notation "S" => Module.Basis.tensorProduct KY KZ
local notation "T" => Module.Basis.tensorProduct bH YZ
local notation "V" => Module.Basis.tensorProduct KY bH
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "IZ" => (1 : Matrix Z Z ℂ)
local notation "sourceProj" => (O ⊗ₖ IY) ⊗ₖ (O ⊗ₖ IZ)
local notation "targetProj" => O ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)

end SymPlGH.CopyPartition
