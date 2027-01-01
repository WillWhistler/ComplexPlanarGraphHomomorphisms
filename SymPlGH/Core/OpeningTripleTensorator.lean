module

public import SymPlGH.Core.OpeningTensoratorLastNaturality
public import SymPlGH.Core.OpenedProductPlacement

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right-associated physical triple tensorator

First balance the last two carriers and then balance their
opened composite with the first carrier. This composite is
coisometric. Naturality on the last two carriers follows
from the last-factor naturality of the binary tensorator.
-/

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

local notation "B" => (U × X)
local notation "V₂" => (U × (X × X))
local notation "V₃" => (U × (X × (X × X)))
local notation "B₂" => (B × B)
local notation "B₃" => (B × (B × B))
local notation "IX" => (1 : Matrix X X ℂ)

variable (P : Matrix U U ℂ) (m : Matrix U (U × U) ℂ) (pass : Matrix (X × U) (U × X) ℂ)

local notation "Q" => openedCarrierSupport P X
local notation "A" => openingTensoratorMatrix (Z := X) P m (projectedMatrixPassage P pass)
local notation "V" => openingTensoratorMatrix (Z := X × X) P m (projectedMatrixPassage P pass)

/-- Compose the supported tensorators in right-associated order. -/
def openingTripleTensoratorMatrix : Matrix V₃ B₃ ℂ :=
  V * (Q ⊗ₖ A)

end SymPlGH.CopyPartition
