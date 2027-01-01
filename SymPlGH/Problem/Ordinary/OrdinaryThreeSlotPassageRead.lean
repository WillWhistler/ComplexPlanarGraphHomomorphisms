module

public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotOperators
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# The two ordinary half-passages in three-slot order

The two directions use the two adjacent crossings in different
orders. Reversing the three positions interchanges those orders
when the original crossing is invariant under pair reversal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {C : Type} [Fintype C] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "assoc" => Equiv.symm (Equiv.prodAssoc C C C)
local notation "I" => (1 : Matrix C C ℂ)

/-- The left pair moves to the right, in the common head-first
three-slot coordinate system. -/
theorem ordinaryPairToRight_read (R : Matrix Pair Pair ℂ) :
    (successiveCablePassage R R).submatrix id assoc = ordinaryFirstTwo R * ordinaryLastTwo R := by
  rw [successiveCablePassage_eq_placements]
  ext p q
  simp only [ordinaryFirstTwo, ordinaryLastTwo, Matrix.submatrix_apply, Matrix.mul_apply, id_eq,
    Equiv.apply_symm_apply]

/-- The right pair moves to the left, with the very same two
adjacent crossings and the opposite time order. -/
theorem ordinaryPairToLeft_read (R : Matrix Pair Pair ℂ) :
    (successiveCarrierPassage R R).submatrix assoc id = ordinaryLastTwo R * ordinaryFirstTwo R := by
  have mate := congrArg Matrix.conjTranspose (ordinaryPairToRight_read Rᴴ)
  simpa only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, ordinaryFirstTwo,
    ordinaryLastTwo, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, successiveCarrierPassage] using mate

end SymPlGH
