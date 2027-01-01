module

public import SymPlGH.Core.SupportedOpeningTensoratorCoordinates

/-!
# Balancing the physical regular tensorator

The physical COPY and the regular support are natural for the
carrier passage. Together with the supported Frobenius laws
this identifies the balancing kernel of the concrete tensorator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical Kronecker TensorProduct

variable {C Y Z : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {n : ℕ}
variable {K X W : Type*} [AddCommGroup K] [Module ℂ K] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W]
variable (basisK : Basis (Fin (n + 2) → C) ℂ K) (basisX : Basis Y ℂ X) (basisW : Basis Z ℂ W)
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "KK" => Module.Basis.tensorProduct basisK basisK
local notation "KX" => Module.Basis.tensorProduct basisK basisX
local notation "KW" => Module.Basis.tensorProduct basisK basisW
local notation "XW" => Module.Basis.tensorProduct basisX basisW
local notation "S" => Module.Basis.tensorProduct KX KW
local notation "T" => Module.Basis.tensorProduct basisK XW
local notation "V" => Module.Basis.tensorProduct KX basisK

end SymPlGH.CopyPartition
