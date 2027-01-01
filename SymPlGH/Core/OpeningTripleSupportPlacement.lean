module

public import SymPlGH.Core.OpeningTripleTensoratorFirstProduct
public import SymPlGH.Core.SupportedTensoratorIsometry

/-!
# Supports on the untouched factors of a triple opening

The outer tensorator already absorbs both base projections.
The unchanged factor may therefore be passed with an identity
matrix in either association.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable (P : Matrix U U ℂ) (m : Matrix U (U × U) ℂ)
  (pass : Matrix (X × U) (U × X) ℂ) (word : Matrix ((X × X) × U) (U × (X × X)) ℂ)

local notation "B" => (U × X)
local notation "Q" => openedCarrierSupport P X
local notation "Q₂" => openedCarrierSupport P (X × X)
local notation "IB" => (1 : Matrix B B ℂ)
local notation "A" => openingTensoratorMatrix (Z := X) P m (projectedMatrixPassage P pass)
local notation "L" => openingTensoratorMatrix (Z := X) P m (projectedMatrixPassage P word)
local notation "R" => openingTensoratorMatrix (Z := X × X) P m (projectedMatrixPassage P pass)

end SymPlGH.CopyPartition
