module

public import SymPlGH.Core.OpenedCarrierMap
public import SymPlGH.Core.BalancedCarrierMultiplication
public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# The placed relative product

The two placed products from three opened carriers to two
are compared with the carrier products by the binary and
ternary tensorators. These are the naturality squares
needed for associativity and the balanced bimodule laws.
-/

@[expose] public section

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
local notation "I" => (1 : Matrix X X ℂ)

/-- The unscaled product applies the carrier merge after
opening and balancing the two copies of the carrier. -/
def openedProductMatrix (P : Matrix U U ℂ) (μ : Matrix X (X × X) ℂ)
    (A : Matrix V₂ B₂ ℂ) : Matrix B B₂ ℂ :=
  (P ⊗ₖ μ) * A

/-- Place the product on the first two opened carriers. -/
def openedProductOnFirst (P : Matrix U U ℂ) (M : Matrix B B₂ ℂ) :
    Matrix B₂ B₃ ℂ :=
  (M ⊗ₖ openedCarrierSupport P X).submatrix id (Equiv.prodAssoc B B B).symm

/-- Place the product on the last two opened carriers. -/
def openedProductOnLast (P : Matrix U U ℂ) (M : Matrix B B₂ ℂ) :
    Matrix B₂ B₃ ℂ :=
  openedCarrierSupport P X ⊗ₖ M

/-- Pass each placement of the opened multiplication across
the tensorator, in fixed right-associated triple coordinates. -/
structure OpenedProductPlacement (P : Matrix U U ℂ) (μ : Matrix X (X × X) ℂ)
    (A : Matrix V₂ B₂ ℂ) (T : Matrix V₃ B₃ ℂ) : Prop where
  first : A * openedProductOnFirst P (openedProductMatrix P μ A) =
    (P ⊗ₖ multiplyFirstPair μ) * T
  last : A * openedProductOnLast P (openedProductMatrix P μ A) =
    (P ⊗ₖ (I ⊗ₖ μ)) * T

end SymPlGH.CopyPartition
