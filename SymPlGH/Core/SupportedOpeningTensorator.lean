module

public import SymPlGH.Core.SupportedMatrixPassage
public import SymPlGH.Core.Physical.PhysicalRegularProductSupport

/-!
# The coisometric tensorator of the regular opening

The tensorator moves the second base factor past the first
carrier by the inverse passage, then multiplies the two base
factors. Its coisometry equation uses the support projections
and the specialness of the base multiplication.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

def SupportedOpeningTensorator.fourFactors {A B C D : Type*} : (A × B) × (C × D) ≃ (A × (B × C)) × D where
  toFun t := ((t.1.1, (t.1.2, t.2.1)), t.2.2)
  invFun t := ((t.1.1, t.1.2.1), (t.1.2.2, t.2))
  left_inv _ := rfl
  right_inv _ := rfl
open SupportedOpeningTensorator

variable {U Y Z : Type*} [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

/-- Move the second base factor to the left of the first carrier. -/
def openingTensoratorSlide (P : Matrix U U ℂ) (c : Matrix (Y × U) (U × Y) ℂ) :
    Matrix ((U × U) × (Y × Z)) ((U × Y) × (U × Z)) ℂ :=
  ((P ⊗ₖ cᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix fourFactors fourFactors

/-- The supported opening tensorator. -/
def openingTensoratorMatrix (P : Matrix U U ℂ) (m : Matrix U (U × U) ℂ)
    (c : Matrix (Y × U) (U × Y) ℂ) :
    Matrix (U × (Y × Z)) ((U × Y) × (U × Z)) ℂ :=
  (m ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * openingTensoratorSlide P c

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n + 2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
