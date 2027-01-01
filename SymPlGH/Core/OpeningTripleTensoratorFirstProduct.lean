module

public import SymPlGH.Core.OpeningTripleTensorator
public import SymPlGH.Core.OpeningTensoratorFirstNaturality

@[expose] public section

attribute [local simp] Function.swap

/-!
# The first-factor multiplication square

The word passage lets the multiplication of the first
two closed carriers move through the tensorator. The
result uses the left-associated triple tensorator in
the same ambient coordinates as the right-associated one.
-/

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

local notation "B" => (U × X)
local notation "V₂" => (U × (X × X))
local notation "V₃" => (U × (X × (X × X)))
local notation "B₂" => (B × B)
local notation "B₃" => (B × (B × B))
local notation "IX" => (1 : Matrix X X ℂ)

variable (P : Matrix U U ℂ) (m : Matrix U (U × U) ℂ)
variable (pass : Matrix (X × U) (U × X) ℂ)
variable (word : Matrix ((X × X) × U) (U × (X × X)) ℂ)

local notation "Q" => openedCarrierSupport P X
local notation "A" => openingTensoratorMatrix (Z := X) P m (projectedMatrixPassage P pass)
local notation "V" => openingTensoratorMatrix (Z := X) P m (projectedMatrixPassage P word)

abbrev associateClosedTriple :
    V₃ ≃ U × ((X × X) × X) :=
  (Equiv.refl U).prodCongr (Equiv.prodAssoc X X X).symm

/-- Compose the tensorators in left-associated order
and read the result in right-associated triple coordinates. -/
def openingTripleTensoratorMatrixOnFirst : Matrix V₃ B₃ ℂ :=
  (V * (A ⊗ₖ Q)).submatrix associateClosedTriple (Equiv.prodAssoc B B B).symm

end SymPlGH.CopyPartition
