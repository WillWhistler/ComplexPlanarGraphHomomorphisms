module

public import SymPlGH.Problem.Ordinary.OrdinaryMatrixHostProduct
public import SymPlGH.Problem.Ordinary.OrdinaryUniformAtomChart

/-!
# The ordinary two-code cut in pair coordinates

The two original adjacent pairs use the same chart. Pair labels
index their Kronecker product in the literal numbered slot order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.TwoSorted (codePairInclusion codePairInclusion_one)
open scoped Matrix Classical Kronecker

variable {C I : Type}

/-- A pair-coordinate chart isometric on the full numbered word
is isometric on the same pairs considered as products. -/
theorem ordinaryPairChart_isometric [Fintype C] [DecidableEq I] (B : Matrix (C × C) I ℂ)
    (iso : (B.submatrix (finTwoArrowEquiv C) id)ᴴ * B.submatrix (finTwoArrowEquiv C) id = 1) :
    Bᴴ * B = 1 := by
  rwa [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at iso

end SymPlGH
